#pragma once
#include "walks.hpp"
#include <deque>

namespace cover {
// Multiply the walk graph by a six-bit mask, always in the current frame.
// A search problem specifies pairs of endpoints that must match, even
// though they have different masks or lie in different layers.
struct Step {
    int u,v,arc,z;
    Cost price;
};
struct Problem {
    int n=0;
    vector<Step> arcs;
    vector<pair<int,int>> pairs;
};

enum Mode { Rim=-1, Bare=0, One=1, Two=2, Three=3, Many=4 };

struct Rules {
    bool root=false;
    vector<pair<int,int>> ordinary[2][64];  // direction, mask -> (new mask, z)
    vector<array<int,3>> closing;           // (old mask, new mask, z)
};

struct Masks {
    const Walks& w;
    const Model& m;
    const Mode mode;
    const int n;
    const Cost cap;
    vector<Rules> rules;
    vector<vector<int>> adj[2];

    Masks(const Walks& graph,Mode k):w(graph),m(w.m),mode(k),n(64*w.vertices),
                                      cap(w.cap),rules(m.types) {
        for (int i=0; i<m.types; ++i) {
            auto& d=m.disk[i];
            for (int z=0; z<(d.bank()?6:1); ++z) build(i,z);
        }
        for (auto& a:adj) a.resize(w.vertices);
        for (int j=0; j<int(w.edges.size()); ++j) {
            auto& e=w.edges[j];
            adj[0][e.u].push_back(j);
            adj[1][e.v].push_back(j);
        }
    }

    void build(int i,int z) {
        const Disk& d=m.disk[i];
        auto& a=rules[i];
        const Message& t=d.message(z);
        vector<int> s=t.marks;
        check(!d.bank() || s.size()>=3,"short bank");
        if (z>=3) s.insert(s.end(),t.marks.end()-3,t.marks.end());
        int l=s.size();
        check(z==0 || l>3,"short nonzero phase");
        for (int j=0; j<l; ++j) {
            if (j>=3) check(s[j]==s[j-3],"period");
            for (int h=max(0,j-2); h<j; ++h) check(s[h]/2!=s[j]/2,"axis");
        }
        auto transport=[&](int b){return m.group.mask[m.group.inverse[t.exit]][b];};
        auto add=[&](int u,int b) {
            int v=transport(b);
            a.ordinary[0][u].emplace_back(v,z);
            a.ordinary[1][v].emplace_back(u,z);
        };
        if (mode!=Many) {
            // 0 or 1 apex. Marks never repeat. The positive single-apex
            // modes specify the maximum number of marks in one corner.
            if (l>max(0,int(mode))) return;
            int bits=0;
            for (int x:(mode>0?s:t.word)) bits |= 1<<x;
            if (mode==Rim) {
                if (d.first.type!='d' || m.disk[d.next].first.type!='d') return;
                check(t.word.size()==1,"one letter per rim sector");
                a.root=true;
            } else if (mode==Bare) a.root=d.first.spare();
            else a.root=l==mode;
            for (int u=0; u<64; ++u) {
                int b=u|bits;
                if (mode==Bare) add(u,std::popcount(unsigned(b))>=4?63:b);
                else if (mode==Rim && std::popcount(unsigned(u))>=4) add(u,63);
                else if (!(u&bits)) add(u,b);
            }
            return;
        }
        // Select two disjoint intervals of six distinct consecutive marks.
        // Each meets a sector in at most three consecutive letters. If z>=3,
        // one extra triple already leaves room for a prefix and suffix.
        int k=min(l,3), pre[4]={},suf[4]={};
        for (int j=1; j<=k; ++j) {
            pre[j]=pre[j-1]|(1<<s[j-1]);
            suf[j]=suf[j-1]|(1<<s[l-j]);
        }
        for (int j=0; j<=k; ++j) add(0,suf[j]);            // skip, or start
        if (l<=3) for (int u=1; u<63; ++u)
            if (!(u&pre[l]) && (u|pre[l])!=63) add(u,u|pre[l]);  // continue
        for (int j=1; j<=k; ++j) for (int h=0; h<=k && j+h<=l; ++h)
            a.closing.push_back({63^pre[j],transport(suf[h]),z}); // finish
    }

    template<class F> void closing(F visit) const {
        for (int j=0; j<m.angles; ++j) {
            auto& e=w.edges[j];
            for (auto [u,v,z]:rules[w.type[e.u]].closing)
                visit(64*e.u+u,64*e.v+v,j,z,w.charge(e,z));
        }
    }
    template<class F> void ordinary(int a,int rev,Cost limit,F visit) const {
        int u=a/64, s=a%64;
        for (int j:adj[rev][u]) {
            auto& e=w.edges[j];
            if (e.lower>=limit) continue;
            int b=64*(rev?e.u:e.v);
            if (e.number<0) {
                int g=w.frame(e,0);
                visit(b+m.group.mask[rev?g:m.group.inverse[g]][s],j,0,e.lower);
            } else {
                for (auto [t,z]:rules[w.type[e.u]].ordinary[rev][s])
                    visit(b+t,j,z,w.charge(e,z));
            }
        }
    }
    // Shortest distances with initial charges. All lengths are nonnegative.
    void relax(vector<Cost>& d,int rev) const {
        std::deque<int> q;
        vector<char> active(n);
        for (int u=0; u<n; ++u) if (d[u]<cap) { q.push_back(u); active[u]=1; }
        while (!q.empty()) {
            int u=q.front(); q.pop_front(); active[u]=0;
            ordinary(u,rev,cap-d[u],[&](int v,int,int,Cost x){
                if (d[u]+x>=d[v]) return;
                d[v]=d[u]+x;
                if (!active[v]) { q.push_back(v); active[v]=1; }
            });
        }
    }
    void segments(vector<Cost>& from,vector<Cost>& to,vector<Cost>& goal) const {
        // A segment starts just after a close, then uses ordinary steps
        // until its last step, which is a close. Compute lower bounds on
        // segments ending and starting at each of the possible boundaries.
        closing([&](int,int v,int,int,Cost){goal[v]=0;});
        from=goal;
        relax(from,0);
        vector<Cost> into(n,cap);
        closing([&](int u,int v,int,int,Cost c){
            into[v]=min(into[v],from[u]+c);
            to[u]=min(to[u],c);
        });
        relax(to,1);
        // The return segment for a segment s -> t costs at least each of
        // into[s] and to[t]. Charge the two rounded-down halves as bounds.
        for (int u=0; u<n; ++u) {
            from[u]=goal[u]==0 ? into[u]/2 : cap;
            if (goal[u]==0) goal[u]=to[u]/2;
            to[u]=cap;
        }
        closing([&](int u,int v,int,int,Cost c){to[u]=min(to[u],c+goal[v]);});
    }

    Problem network() const {
        vector<Cost> from(n,cap), to(n,cap), goal;
        if (mode==Many) {
            goal.resize(n,cap);
            segments(from,to,goal);
        } else {
            for (int u=0; u<w.pre; ++u) if (rules[w.type[u]].root)
                from[64*u]=to[64*u+63]=0;
        }
        relax(from,0);
        relax(to,1);

        // For Many, layer j counts completed intervals. Only closes advance
        // a layer. Each original vertex gets three adjacent copies.
        Problem g;
        vector<int> code(n,-1);
        auto index=[&](int i) {
            if (code[i]<0) {
                code[i]=g.n;
                g.n+=mode==Many?3:1;
            }
            return code[i];
        };
        for (int u=0; u<n; ++u) if (from[u]+to[u]<cap) {
            ordinary(u,0,cap-from[u],[&](int v,int j,int z,Cost c){
                if (from[u]+c+to[v]>=cap) return;
                int a=index(u),b=index(v);
                g.arcs.push_back({a,b,j,z,c});
                if (mode==Many) g.arcs.push_back({a+1,b+1,j,z,c});
            });
        }
        if (mode==Many) {
            vector<char> seen(n);
            closing([&](int u,int v,int j,int z,Cost c){
                if (from[u]+c+goal[v]>=cap) return;
                int a=index(u),b=index(v);
                g.arcs.push_back({a,b+1,j,z,c});
                g.arcs.push_back({a+1,b+2,j,z,c});
                if (!seen[v]) { g.pairs.emplace_back(b,b+2); seen[v]=1; }
            });
        } else {
            for (int u=0; u<w.pre; ++u) if (rules[w.type[u]].root) {
                int a=code[64*u],b=code[64*u+63];
                if (a>=0 && b>=0) g.pairs.emplace_back(a,b);
            }
        }
        cout<<"mode "<<mode<<", masked graph "<<g.n<<" vertices, "<<g.arcs.size()
            <<" arcs, "<<g.pairs.size()<<" root pairs, t="<<elapsed()<<endl;
        return g;
    }
};
}
