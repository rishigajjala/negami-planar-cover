#pragma once

// Independent short-face verifier. Read only the disk catalog and the
// charge table. The proof uses no reflection symmetry of the charges.
#include "../proof/model.hpp"
#include <functional>
#include <unordered_map>

namespace cover::physical {

using Word = vector<int>;
using Code = std::uint64_t;

inline int move_letter(const Group& G, int p, int v) {
    return G.p[p][v%6] + (v>=6 ? 6 : 0);
}

// Canonical under a simultaneous change of labels and a rotation.
inline bool least(const Group& G, const Word& w) {
    int n=int(w.size());
    for (int r=0; r<n; ++r) for (int p=0; p<48; ++p) {
        for (int j=0; j<n; ++j) {
            int z=move_letter(G,p,w[(r+j)%n]);
            if (z < w[j]) return false;
            if (z > w[j]) break;
        }
    }
    return true;
}

// Six distinct marks if q=1, none if q=0. The two initial labels may
// be chosen in advance since their axes must differ.
inline vector<Word> words(const Group& G, int n, int q) {
    vector<Word> answer;
    Word w(n);
    std::function<void(int,int)> gen = [&](int i, int used) {
        if (i==n) {
            if (used!=(q?63:0)) return;
            if (w.back()%6/2==w[0]%6/2 || w.back()%6==w[1]%6 ||
                w[n-2]%6==w[0]%6) return;
            if (!q && n%3==0 && std::equal(w.begin()+3,w.end(),w.begin())) return;
            if (least(G,w)) answer.push_back(w);
            return;
        }
        if (q && n-i < 6-std::popcount(unsigned(used))) return;
        for (int x=0; x<6; ++x) {
            if (i<2 && x!=2*i) continue;
            if ((i>=1 && x/2==w[i-1]%6/2) || (i>=2 && x==w[i-2]%6)) continue;
            w[i]=x;
            gen(i+1,used);
            if (q && !(used>>x&1)) {
                w[i]=x+6;
                gen(i+1,used|(1<<x));
            }
        }
    };
    gen(0,0);
    return answer;
}

struct Counts {
    Cost words=0, occurrences=0, links=0, vertices=0, arcs=0, scans=0, seeds=0;
};

// Phases are in Z/(4n). Every edge advances strictly between 0 and 4n.
// Thus every walk making one turn uses exactly one edge across any cut.
// For a block B of possible sources of that edge, start at *any* of them
// and take a crossing edge. Then all subsequent edges are noncrossing.
// If the shortest such path to s in B costs >=2D, every cycle at s passes.
// Recursively split the remaining sources until equality of endpoints is
// exact. Even a signed edge is harmless in the strict phase order.
class Circuit {
    struct Arrow { int to; Cost cost; };
    struct Point { int phase; vector<Arrow> exits; };
    vector<Point> a;
    vector<vector<int>> at;
    vector<Cost> distance;
    int m, cut;
    Cost threshold;
    Counts& stats;

    int rank(int u) const { return (a[u].phase+m-cut-1)%m; }
    void scan(vector<int> block) {
        ++stats.scans;
        std::fill(distance.begin(),distance.end(),infinity);
        for (int u:block)
            for (auto [v,c]:a[u].exits)
                if (rank(v)<rank(u)) distance[v]=min(distance[v],c);
        for (int r=0; r<m; ++r)
            for (int u:at[(r+cut+1)%m])
                if (distance[u]!=infinity)
                    for (auto [v,c]:a[u].exits)
                        if (rank(v)>r) distance[v]=min(distance[v],distance[u]+c);
        const size_t initial=block.size();
        std::erase_if(block,[this](int s){ return distance[s]>=threshold; });
        if (block.empty()) return;
        check(initial>1,"short physical face below threshold");
        if (block.size()==1) {
            scan(std::move(block));
            return;
        }
        auto middle=block.begin()+block.size()/2;
        scan(vector<int>(block.begin(),middle));
        scan(vector<int>(middle,block.end()));
    }
public:
    Circuit(int n,Cost D, Counts& z):at(4*n),m(4*n),cut(-1),threshold(2*D),stats(z){}
    int point(int phase) {
        check(0<=phase && phase<m && a.size()<(1u<<26),"phase or point limit");
        int v=int(a.size());
        at[phase].push_back(v);
        a.push_back({phase,{}});
        ++stats.vertices;
        return v;
    }
    void arc(int u,int v,Cost c,int advance) {
        check(advance>0 && advance<m && (a[u].phase+advance)%m==a[v].phase,
              "incorrect physical phase advance");
        a[u].exits.push_back({v,c});
        ++stats.arcs;
    }
    void verify() {
        // Choose a cut with few distinct sources. For each source the
        // outgoing arcs cross nested sets of cuts, measured from its phase.
        vector<vector<int>> sources(m);
        for (int u=0; u<int(a.size()); ++u) {
            int t=a[u].phase, span=0;
            for (auto [v,c]:a[u].exits) span=max(span,(a[v].phase-t+m)%m);
            for (int j=0; j<span; ++j) sources[(t+j)%m].push_back(u);
        }
        cut=0;
        for (int r=1; r<m; ++r)
            if (sources[r].size()<sources[cut].size()) cut=r;
        stats.seeds+=sources[cut].size();
        distance.resize(a.size());
        if (!sources[cut].empty()) scan(std::move(sources[cut]));
    }
};

struct Positions {
    int h,i,p;
    vector<int> entry,exit;
};
struct Touch {
    int from,to,e,advance;
};
struct State {
    int r;
    vector<pair<int,int>> points;
    int id(int token,int phase,Circuit& circuit) {
        for (auto [k,v]:points) if (k==token) return v;
        int v=circuit.point(phase);
        points.emplace_back(token,v);
        return v;
    }
};

class Checker {
    const Model& M;
    const Group& G;
    struct Step { int to, frame, e; };
    vector<vector<Step>> next;
    vector<int> length;
    std::unordered_map<Code,vector<pair<int,int>>> patterns;
    vector<int> occurrence;
    int key(int h,int i,int p) const { return (h*M.types+i)*48+p; }

    void index() {
        // Get all possible letters immediately before and after a corner
        // by propagation on the direct transfer table. Two successive
        // corners cannot both be empty, verified below on every transfer.
        vector<int> previous(M.types,-1),before(M.types),after(M.types);
        for (int i=0; i<M.types; ++i) {
            const Disk& d=M.disk[i];
            check(d.next>=0 && d.next<M.types && previous[d.next]<0,"port rotation");
            previous[d.next]=i;
            length[i]=int(d.side[0].word.size());
            check(length[i]<=10,"physical corner length");
            if (d.bank()) {
                for (int k=0; k<3; ++k) {
                    auto& marks=d.side[k].marks;
                    check(marks.size()>=3,"short periodic bank");
                    if (k>0) check(std::set<int>(marks.begin(),marks.end()).size()<marks.size(),
                                   "new phase eligible for single-apex face");
                }
            }
        }
        for (int e=0; e<int(M.link.size()); ++e) {
            const Link& t=M.link[e];
            int i=previous[t.i], j=t.j;
            int g=G.product[M.disk[i].side[0].exit][t.g];
            next[i].push_back({j,g,e});
            const auto& a=M.disk[i].side[0].word;
            const auto& b=M.disk[j].side[0].word;
            check(!a.empty() || !b.empty(),"successive empty corners");
            if (!a.empty()) before[j] |= 1<<move_letter(G,G.inverse[g],a.back());
            if (!b.empty()) after[i] |= 1<<move_letter(G,g,b.front());
        }
        for (int i=0; i<M.types; ++i)
            for (auto [j,g,e]:next[i]) {
                if (length[i]==0)
                    for (int c=0; c<12; ++c) if (before[i]>>c&1)
                        before[j] |= 1<<move_letter(G,G.inverse[g],c);
                if (length[j]==0)
                    for (int c=0; c<12; ++c) if (after[j]>>c&1)
                        after[i] |= 1<<move_letter(G,g,c);
            }
        for (int i=0; i<M.types; ++i) for (int p=0; p<48; ++p) {
            check(before[i] && after[i],"stranded disk");
            for (int a=0; a<12; ++a) if (before[i]>>a&1) {
                Code k=16+move_letter(G,p,a);
                for (int x:M.disk[i].side[0].word) k=16*k+move_letter(G,p,x);
                for (int b=0; b<12; ++b) if (after[i]>>b&1)
                    patterns[16*k+move_letter(G,p,b)].emplace_back(i,p);
            }
        }
    }

    void test(const Word& w,Counts& z) {
        const int n=int(w.size());
        const bool square=w==Word{0,2,1,3};
        ++z.words;
        vector<Positions> pos;
        for (int h=0; h<n; ++h) {
            Code k=16+w[(h+n-1)%n];
            for (int l=0; l<=n; ++l) {
                k=16*k+w[(h+l)%n];
                auto it=patterns.find(k);
                if (it==patterns.end()) continue;
                for (auto [i,p]:it->second) {
                    // A surviving 0213 has a bare edge. Rotate and relabel
                    // so this edge enters letter 0. The endpoint must be
                    // the starting port of the corner emitting that site.
                    if (square && (n-h)%n<l && (h!=0 || !M.disk[i].first.spare())) continue;
                    int& id=occurrence[key(h,i,p)];
                    check(id<0 && length[i]==l,"occurrence collision");
                    id=int(pos.size());
                    pos.push_back({h,i,p,vector<int>(M.count[i],-1),
                                    vector<int>(M.count[M.disk[i].next],-1)});
                }
            }
        }
        z.occurrences+=pos.size();
        // A position has an entry state per compatible incoming port
        // state, and similarly on exit. Each splits further by token.
        vector<Touch> transfers;
        vector<State> states;
        auto state=[&](vector<int>& table,int r) {
            check(0<=r && r<int(table.size()),"wrong state at position");
            if (table[r]<0) {
                table[r]=int(states.size());
                states.push_back({r,{}});
            }
            return table[r];
        };
        for (auto& u:pos) {
            int h=(u.h+length[u.i])%n;
            for (auto [j,g,e]:next[u.i]) {
                int b=occurrence[key(h,j,G.product[u.p][g])];
                if (b<0) continue;
                const auto& t=M.link[e];
                int out=state(u.exit,t.from-M.off[t.i]);
                int in=state(pos[b].entry,t.to-M.off[t.j]);
                transfers.push_back({out,in,e,length[u.i] && length[j] ? 3:1});
            }
        }
        for (auto& o:pos) {
            occurrence[key(o.h,o.i,o.p)]=-1;
            std::erase(o.entry,-1);
            std::erase(o.exit,-1);
        }
        z.links+=transfers.size();

        // A nonempty position starts at 4h and ends at 4(h+l)-3.
        // An empty position starts at 4h-2 and ends at 4h-1.
        // Thus a transfer advances by three exactly when both positions
        // are nonempty, and otherwise by one. The total advance per turn
        // is 4n, by cancellation of the endpoint shifts at each position.
        Circuit circuit(n,M.D,z);
        for (const auto& o:pos) {
            int l=length[o.i];
            int pre=(4*o.h+4*n-(l?0:2))%(4*n);
            int inc=l?4*l-3:1;
            int post=(pre+inc)%(4*n);
            for (int a:o.entry) for (int b:o.exit) {
                State& u=states[a];
                State& v=states[b];
                int h=M.corner(o.i,u.r,v.r);
                int i=u.id(M.in[h],pre,circuit);
                int j=v.id(M.out[h],post,circuit);
                circuit.arc(i,j,M.base[h],inc);
            }
        }
        for (auto [s,t,j,inc]:transfers)
            for (auto [x,u]:states[s].points)
                for (auto [y,v]:states[t].points)
                    circuit.arc(u,v,M.link[j].fee+M.F(x,y),inc);
        circuit.verify();
    }
public:
    explicit Checker(const Model& model):M(model),G(M.group),next(M.types),
        length(M.types),occurrence(10*M.types*48,-1) { index(); }

    void verify() {
        Cost total=0;
        for (int n=4; n<=10; ++n) for (int q=0; q<=1 && n>=6*q; ++q) {
            Counts z;
            for (auto& w:words(G,n,q)) {
                try { test(w,z); }
                catch (...) {
                    std::cerr<<"word";
                    for (int x:w) std::cerr<<" "<<x;
                    std::cerr<<std::endl;
                    throw;
                }
            }
            cout<<"n "<<n<<" q "<<q<<" words "<<z.words<<" positions "<<z.occurrences
                <<" links "<<z.links<<" points "<<z.vertices<<" arcs "<<z.arcs
                <<" cut size "<<z.seeds<<" scans "<<z.scans<<" elapsed "<<elapsed()<<endl;
            total+=z.words;
        }
        check(total==1733,"physical orbit count");
        cout<<"Verified all "<<total<<" oriented short physical words."<<endl;
    }
};

} // namespace cover::physical
