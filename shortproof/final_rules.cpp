// Extra audit of all finite-state rules and the bisection search.
#include "../proof/search.hpp"
#include <random>

using namespace cover;

int carry(const Group::Perm& p,int s) {
    int t=0;
    for(int a=0;a<6;++a) if(s>>a&1)t|=1<<p[a];
    return t;
}

void catalog_tests(const Walks& w) {
    const Model& m=w.m;
    int long_count=0, skipped=0;
    for(const Disk& d:m.disk){
        for(size_t r=0;r<d.side.size();r++){
            const auto& a=d.side[r];
            vector<int> marks;
            for(int x:a.word)if(x>=6)marks.push_back(x-6);
            check(marks==a.marks,"word and marks");
            if(r || marks.size()>3){
                check(std::set<int>(marks.begin(),marks.end()).size()<marks.size(),
                      "skipped distinct list of marks");
                ++skipped;
            }
            if(d.bank()){
                ++long_count;
                check(marks.size()>=3,"bank length");
                for(size_t j=3;j<marks.size();++j)
                    check(marks[j]==marks[j-3],"bank period");
            }
        }
    }
    for(auto& e:w.edges){
        check(e.lower>=0,"negative reduced edge");
        int i=w.type[e.u], j=w.type[e.v];
        if(e.number<0){
            const auto& t=m.link[-1-e.number];
            check(e.u>=w.pre && e.v<w.pre && m.disk[i].next==t.i && t.j==j,
                  "transfer incidence");
            check(w.frame(e,0)==t.g,"transfer frame");
        }else{
            check(e.u<w.pre && e.v>=w.pre && i==j,"angular incidence");
            check(w.frame(e,0)==m.disk[i].side[0].exit,"angular frame");
            check(w.charge(e,0)>=e.lower,"angular lower bound");
        }
    }
    check(Cost(48)*64*w.vertices<(Cost(1)<<31),"vertex indexing");
    check(Cost(64)*w.edges.size()<(Cost(1)<<31),"arc indexing");
    cout<<"checked "<<long_count<<" bank messages and "<<skipped
        <<" excluded messages, "<<w.edges.size()<<" base arcs"<<endl;
}

void rules(const Walks& w,Mode mode) {
    const Model& m=w.m;
    const Group& group=m.group;
    Masks f(w,mode);
    Cost tests=0;
    for(int i=0;i<m.types;++i) {
        auto& d=m.disk[i];
        auto& a=f.rules[i];
        auto& t=d.side[0];
        int bits=int(t.marks.size());
        bool available;
        if(mode==-1)
            available=!bits && d.first.type=='d' && m.disk[d.next].first.type=='d';
        else if(!mode)
            available=!bits;
        else
            available=bits<=mode && std::set<int>(t.marks.begin(),t.marks.end()).size()==t.marks.size();
        bool start=false;
        if(available){
            if(mode==-1) {
                check(t.word.size()==1,"bareless word");
                start=true;
            }else if(mode==0)
                start=(d.first.type=='s' || d.first.type=='b');
            else if(mode==4)
                start=bits>0;
            else
                start=bits==mode;
        }
        check(a.root==start,"root rule");
        vector<vector<int>> inverse(64);
        for(int s=0;s<64;++s){
            vector<int> targets;
            for(auto [y,z]:a.ordinary[0][s]){
                check(z==0,"unexpected phase");
                targets.push_back(y);
                inverse[y].push_back(s);
            }
            for(int p=0;p<48;++p) {
                ++tests;
                bool ok=available;
                int result=carry(group.p[p],s);
                // In mode zero the full set represents *every* subset
                // with four or more letters. Canonicalize even when the
                // current emission is empty. A reachable mask is already
                // canonical, while this test visits all 64 masks.
                if(mode==0 && std::popcount(unsigned(result))>=4)result=63;
                if(ok) for(int x:t.word){
                    int bit=1<<group.p[p][x%6];
                    if(mode>0){
                        if(x<6)continue;
                        if(result&bit)ok=false;
                        result|=bit;
                    }else if(mode==0){
                        result|=bit;
                        if(std::popcount(unsigned(result))>=4)result=63;
                    }else if(std::popcount(unsigned(result))>=4)
                        result=63;
                    else {
                        if(result&bit)ok=false;
                        result|=bit;
                    }
                }
                int q=group.product[p][t.exit];
                check(targets.size()==size_t(ok),"transition existence");
                if(ok && carry(group.p[q],targets.front())!=result){
                    std::cerr<<"mode "<<mode<<" disk "<<i<<" mask "<<s<<" phase "<<p
                             <<" word length "<<t.word.size()<<" expected "<<result
                             <<" got "<<carry(group.p[q],targets.front())<<endl;
                    throw std::runtime_error("global mask transport");
                }
            }
        }
        for(int y=0;y<64;++y){
            vector<int> old;
            for(auto [x,z]:a.ordinary[1][y]){
                check(z==0,"reverse phase");
                old.push_back(x);
            }
            check(inverse[y]==old,"inverse relation");
        }
    }
    cout<<"checked mode "<<mode<<" on "<<tests<<" root, mask and frame combinations"<<endl;
}

// Compare bisection with an explicit full-product shortest-path computation.
// Arc costs include zero, exact-threshold paths and deliberately cheap paths.
void bisection(const Walks& w) {
    std::mt19937 random(20261215);
    vector<int> representative(48,-1);
    for(size_t j=0;j<w.edges.size();++j)
        representative[w.frame(w.edges[j],0)]=int(j);
    vector<int> arc;
    for(int e:representative)if(e>=0)arc.push_back(e);
    int passed=0,failed=0;
    for(int trial=0;trial<2000;++trial){
        Problem g;
        g.n=2+int(random()%10);
        for(int u=0;u<g.n;++u) {
            if(random()%3)g.pairs.emplace_back(u,(u+1+int(random()%(g.n-1)))%g.n);
            int count=random()%6;
            for(int j=0;j<count;++j){
                int id=arc[random()%arc.size()];
                g.arcs.push_back({u,int(random()%g.n),id,0,(random()%10)*w.cap/8});
            }
        }
        bool expected=true;
        for(auto [s,z]:g.pairs){
            vector<Cost> d(48*g.n,infinity);
            d[s*48]=0;
            bool change;
            do{
                change=false;
                for(auto e:g.arcs)for(int p=0;p<48;++p){
                    int q=w.m.group.product[p][w.frame(w.edges[e.arc],0)];
                    Cost t=d[48*e.u+p]+e.price;
                    auto& c=d[48*e.v+q];
                    if(c>t){c=t;change=true;}
                }
            }while(change);
            if(d[48*z]<w.cap)expected=false;
        }
        bool got=true;
        try{
            Search v(w,g,false);
            vector<int> ids(g.arcs.size());
            std::iota(ids.begin(),ids.end(),0);
            std::shuffle(ids.begin(),ids.end(),random);
            v.divide(g.pairs,ids);
        }catch(const std::runtime_error& err){
            if(std::string(err.what())!="underpaid face with zero or one apex")throw;
            got=false;
        }
        check(got==expected,"bisection versus full product");
        if(got)++passed;
        else ++failed;
    }
    check(passed && failed,"ineffective bisection test");
    cout<<"full-product comparison on "<<passed<<" successful and "
        <<failed<<" failing graphs"<<endl;
}

// A literal scan may ignore a letter only when inactive. Otherwise it
// must continue a block with a new letter. The sixth letter closes it.
// An inactive scan may start again, including within the same sector.
using Moves=std::set<array<int,3>>;
void many_rules(const Walks& w){
    Masks f(w,Many);
    const Model& m=w.m;
    Cost scans=0,ordinary=0,closing=0;
    for(int i=0;i<m.types;++i){
        const Disk& d=m.disk[i];
        const Rules& a=f.rules[i];
        Moves expected[2],recorded[3];
        for(int x=0;x<64;++x){
            for(auto [y,z]:a.ordinary[0][x])recorded[0].insert({x,y,z});
            for(auto [y,z]:a.ordinary[1][x])recorded[1].insert({y,x,z});
        }
        for(auto row:a.closing)recorded[2].insert(row);
        for(int z=0;z<(d.bank()?6:1);++z){
            auto& msg=d.message(z);
            for(int start=0;start<63;++start){
                std::set<pair<int,int>> current{{start,0}};
                auto read=[&](int x){
                    std::set<pair<int,int>> next;
                    for(auto [mask,done]:current){
                        if(!mask)next.emplace(0,done);
                        if(mask>>x&1)continue;
                        int t=mask|(1<<x);
                        if(t==63)next.emplace(0,done+1);
                        else next.emplace(t,done);
                    }
                    current=std::move(next);
                };
                for(int c:msg.word)if(c>=6)read(c-6);
                std::set<pair<int,int>> base;
                for(int t=(z>=3?1:0);t<=(z>=3?9:0);++t){
                    if(t)for(int j=int(msg.marks.size())-3;j<int(msg.marks.size());++j)
                        read(msg.marks[j]);
                    ++scans;
                    if(t<=1)base=current;
                    else check(base==current,"extra period changed block choices");
                }
                for(auto [mask,done]:base){
                    check(done<=1,"sector closes two intervals");
                    int y=0;
                    for(int x=0;x<6;++x)
                        if(mask>>m.group.p[msg.exit][x]&1)y|=1<<x;
                    expected[done].insert({start,y,z});
                }
            }
        }
        check(expected[0]==recorded[0] && expected[0]==recorded[1],"ordinary ear rules");
        check(expected[1]==recorded[2],"ear closes");
        ordinary+=expected[0].size();
        closing+=expected[1].size();
    }
    cout<<"many rule tests "<<scans<<", ordinary "<<ordinary<<", closing "<<closing<<endl;
}

// Paths in these synthetic tests all have exactly one marked letter. The
// axis totals must therefore fail and the search should visit every cheap
// identity-frame return, even parallel paths sharing the same endpoints.
void many_paths(const Walks& w){
    vector<int> one,transfer;
    vector<int> exemplar(48,-1),marked(48,-1);
    for(int j=0;j<int(w.edges.size());++j){
        const auto& e=w.edges[j];
        if(e.number>=0) {
            size_t n=w.m.disk[w.type[e.u]].side[0].marks.size();
            if(n==1)marked[w.frame(e,0)]=j;
            if(n==0)exemplar[w.frame(e,0)]=j;
        }else {
            exemplar[w.frame(e,0)]=j;
        }
    }
    for(int j:exemplar)if(j>=0)transfer.push_back(j);
    for(int j:marked)if(j>=0)one.push_back(j);
    check(!one.empty() && !transfer.empty(),"test representatives");
    std::mt19937 random(20261216);
    Cost total=0;
    for(int t=0;t<1000;++t){
        Problem g;
        g.n=12;
        for(int r=0;r<3;++r)g.pairs.emplace_back(r,9+r);
        for(int j=0;j<9;++j){
            int target=3+3*(j/3);
            for(int k=0;k<12;++k){
                int id=(j<3?one[random()%one.size()]:transfer[random()%transfer.size()]);
                int u=target+int(random()%3);
                g.arcs.push_back({j,u,id,0,Cost(random()%8)*(w.cap/16)});
            }
        }
        Cost expected=0;
        for(auto [start,goal]:g.pairs){
            for(auto a:g.arcs)if(a.u==start)
                for(auto b:g.arcs)if(b.u==a.v)
                    for(auto c:g.arcs)if(c.u==b.v && c.v==goal){
                        int x=w.frame(w.edges[a.arc],0);
                        int y=w.frame(w.edges[b.arc],0);
                        int z=w.frame(w.edges[c.arc],0);
                        if(w.m.group.product[x][w.m.group.product[y][z]]==0 &&
                           a.price+b.price+c.price<w.cap)++expected;
                    }
        }
        vector<int> arcs(g.arcs.size());
        std::iota(arcs.begin(),arcs.end(),0);
        Search verify(w,g,true);
        verify.divide(g.pairs,arcs);
        check(expected==verify.returns && verify.balanced==0,"many paths lost");
        total+=expected;
    }
    check(total>0,"ineffective many test");
    cout<<"matched "<<total<<" many-mode identity returns on 1000 graphs"<<endl;
}

int main(int argc,char**argv){
    check(argc==3,"usage: final_rules catalog charges");
    Model m(argv[1],argv[2]);
    Walks w(m);
    catalog_tests(w);
    for(Mode mode:{Rim,Bare,One,Two,Three})rules(w,mode);
    many_rules(w);
    bisection(w);
    many_paths(w);
}
