// Check the final Many network with a separate reverse traversal.
// Reconstruct the raw price and the two literal intervals on every
// returning path. Include no code from the production path enumerator.
#include "../proof/masks.hpp"

namespace cover::ring_audit {
using List=vector<int>;
using Pairs=vector<pair<int,int>>;
using Frame=Group::Perm;

struct Engine {
    const Walks& w;
    const Model& m;
    const Problem& g;
    const Cost limit;
    List head,tail,root;
    vector<Cost> f,b;
    vector<char> active;
    array<int,72> history;
    Cost visits=0,leaves=0,returns=0,balanced=0;

    Engine(const Walks& x,const Problem& y):w(x),m(x.m),g(y),limit(x.cap),
        head(g.n),tail(g.arcs.size()),root(g.n/3,-1),f(g.n),b(g.n),active(g.n) {
        check(g.n%3==0 && g.arcs.size()<(1u<<29),"network dimensions");
        auto bind=[&](int u,int v){
            check(0<=u && u<g.n,"endpoint");
            int& x=root[u/3];
            if(x==-1)x=v;
            check(x==v,"ambiguous projected vertex");
        };
        for(const auto& a:g.arcs){
            const auto& e=w.edges[a.arc];
            bind(a.u,e.u);bind(a.v,e.v);
            check(a.u%3<2 && (a.v%3==a.u%3 || a.v%3==a.u%3+1),"layer");
            check(a.v%3==a.u%3 || e.number>=0,"closing transfer");
            check(a.price==w.charge(e,a.z) && a.price>=0 && a.price<limit,"price");
        }
        for(auto [s,t]:g.pairs)check(s%3==0 && t==s+2 && root[s/3]>=w.pre,"pair");
    }

    Frame product(const Frame& p,int k) const {
        Frame q;
        for(int i=0;i<6;++i)q[i]=p[m.group.p[k][i]];
        return q;
    }

    // history is in reverse chronological order. Read in the positive
    // direction and apply the actual permutations to every mark.
    void validate(int depth,Cost cost) {
        check(depth>0 && depth%2==0 && depth<=70,"return length");
        ++returns;
        Frame frame{0,1,2,3,4,5};
        Cost raw=0;
        int letters[36*24],n=0,count[6]={};
        std::uint64_t possible[6]={};
        int begin[2]={},end[2]={},closed=0;
        for(int j=depth-1;j>0;j-=2) {
            const auto& turn=g.arcs[history[j-1]];
            const auto& step=g.arcs[history[j]];
            const auto& a=w.edges[turn.arc];
            const auto& e=w.edges[step.arc];
            const auto& previous=w.edges[g.arcs[history[(j+1)%depth]].arc];
            check(a.number>=0 && e.number<0 && previous.number>=0,"alternation");
            check(previous.v==e.u && e.v==a.u,"walk continuity");
            const auto& link=m.link[-1-e.number];
            int i=w.type[a.u];
            int old=w.type[previous.u];
            int in=m.off[i]+(a.number-m.start[i])/m.count[m.disk[i].next];
            int out=m.off[m.disk[old].next]+(previous.number-m.start[old])%m.count[m.disk[old].next];
            check(link.from==out && link.to==in,"link states");
            raw+=link.fee+m.F(m.out[previous.number],m.in[a.number])+m.pay(a.number,turn.z);
            frame=product(frame,link.g);
            const auto& msg=m.disk[i].message(turn.z);
            int first=n;
            for(int x:msg.word)if(x>=6){
                int v=frame[x-6];
                ++count[v];letters[n++]=v;
            }
            if(turn.z>=3) {
                check(n-first>=3,"incomplete marking period");
                for(int r=0;r<3;++r) {
                    int v=letters[n-3];
                    ++count[v];letters[n++]=v;
                    possible[v]|=std::uint64_t(1)<<(j/2);
                }
            }
            if(turn.u%3!=turn.v%3){
                check(closed<2,"extra interval");
                begin[closed]=first;end[closed]=n;++closed;
            }
            frame=product(frame,msg.exit);
        }
        check(raw==cost && frame==Frame{0,1,2,3,4,5},"original price or frame");
        check(closed==2 && n>=12,"too few intervals");
        // A selected interval must end in its recorded closing sector.
        auto good=[&](int u){
            int mask=0;
            for(int j=u;j>u-6;--j)mask|=1<<letters[j<0?j+n:j];
            return mask==63;
        };
        bool found=false;
        for(int i=begin[0];i<end[0] && !found;++i)if(good(i))
            for(int j=begin[1];j<end[1];++j)
                if(j-i>=6 && n-(j-i)>=6 && good(j)){found=true;break;}
        check(found,"no literal pair of intervals");
        if(count[0]+count[1]!=count[2]+count[3] ||
           count[0]+count[1]!=count[4]+count[5])return;
        ++balanced;
        // For each label, possible is the bit set of expandable banks
        // where one more period increases this label's count.
        for(int x=0;x<6;++x)for(int y=0;y<6;++y)
            if(count[x]<count[y] && (possible[x] & ~possible[y])==0)return;
        throw std::runtime_error("surviving identity walk");
    }

    // Search back from the target. Keep the frame taking the current
    // native labels into the target coordinates.
    void visit(int x,int source,int p,int depth,Cost cost) {
        ++visits;
        if(x==source && p==0)validate(depth,cost);
        for(int h=head[x];h>=0;h=tail[h]){
            const auto& a=g.arcs[h];
            Cost y=cost+a.price;
            if(y+f[a.u]>=limit)continue;
            int q=m.group.inverse[w.frame(w.edges[a.arc],a.z)];
            check(depth<72,"angular depth");
            history[depth]=h;
            visit(a.u,source,m.group.product[p][q],depth+1,y);
        }
    }

    void prepare(const List& arcs,bool backward) {
        for(int j:arcs){
            const auto& e=g.arcs[j];
            head[e.u]=head[e.v]=-1;
        }
        for(int j:arcs) {
            const auto& e=g.arcs[j];
            int x=backward?e.v:e.u;
            tail[j]=head[x];
            head[x]=j;
        }
    }

    // Multi-source queue relaxation first from the targets, then from
    // the sources. The second pass can use the first pass as a bound.
    void distances(const List& arcs,const Pairs& pairs,bool backward) {
        prepare(arcs,backward);
        auto& d=backward?b:f;
        for(int j:arcs){
            const auto& e=g.arcs[j];
            d[e.u]=d[e.v]=limit;
        }
        std::deque<int> q;
        for(auto [s,t]:pairs)d[s]=d[t]=limit;
        for(auto [s,t]:pairs) {
            int u=backward?t:s;
            d[u]=0;
            q.push_back(u);active[u]=true;
        }
        while(!q.empty()) {
            int u=q.front();q.pop_front();active[u]=false;
            for(int j=head[u];j>=0;j=tail[j]) {
                const auto& e=g.arcs[j];
                int v=backward?e.u:e.v;
                Cost p=d[u]+e.price;
                if(p>=d[v] || (!backward && p+b[v]>=limit))continue;
                d[v]=p;
                if(!active[v]){q.push_back(v);active[v]=true;}
            }
        }
    }

    void part(const Pairs& pairs,const List& arcs,int depth){
        if(pairs.empty() || arcs.empty())return;
        // Include isolated endpoints in initialization on every subproblem.
        for(auto [s,t]:pairs)head[s]=head[t]=-1;
        distances(arcs,pairs,true);
        distances(arcs,pairs,false);
        Pairs subset;
        for(auto [s,t]:pairs)if(f[t]<limit && b[s]<limit)subset.emplace_back(s,t);
        if(subset.empty())return;
        List live;
        for(int j:arcs){
            const auto& e=g.arcs[j];
            if(f[e.u]+e.price+b[e.v]<limit)live.push_back(j);
        }
        if(depth<=1)cout<<"level "<<depth<<" pairs "<<subset.size()
            <<" edges "<<live.size()<<" t "<<elapsed()<<endl;
        if(live.empty())return;
        if(subset.size()==1) {
            ++leaves;
            auto [s,t]=subset.front();
            head[t]=-1;
            prepare(live,true);
            visit(t,s,0,0,0);
            return;
        }
        int n=int(subset.size());
        for(int i=0;i<3;++i){
            int l=n*i/3,r=n*(i+1)/3;
            if(l<r)part(Pairs(subset.begin()+l,subset.begin()+r),live,depth+1);
        }
    }
    void run() {
        List ids(g.arcs.size());
        std::iota(ids.begin(),ids.end(),0);
        part(g.pairs,ids,0);
        cout<<"reverse leaves "<<leaves<<" prefixes "<<visits<<" returns "<<returns
            <<" axis balanced "<<balanced<<" elapsed "<<elapsed()<<endl;
        check(returns==34566456 && balanced==3024502,"different final counts");
    }
};
}

int main(int argc,char**argv){
    using namespace cover;
    try{
        elapsed();
        check(argc==3,"usage: many_exact catalog charges");
        Model m(argv[1],argv[2]);
        Walks w(m);
        auto g=Masks(w,Many).network();
        ring_audit::Engine(w,g).run();
        return 0;
    }catch(const std::exception& e){
        std::cerr<<"failed: "<<e.what()<<std::endl;
        return 1;
    }
}
