#pragma once
#include "masks.hpp"

namespace cover {
// Test paths from s to t with matching pair and identity permutation.
// Capped distances ignore the permutation and, initially, endpoint matching.
struct Search {
    const Walks& w;
    const Problem& g;
    const bool many;
    const Cost cap;
    vector<Cost> from,to;
    vector<int> first,next,copy;
    vector<array<Cost,48>> best;
    vector<pair<int,int>> path;
    Cost leaves=0,visits=0,returns=0,balanced=0;

    Search(const Walks& graph,const Problem& problem,bool multiple)
        :w(graph),g(problem),many(multiple),cap(w.cap),from(g.n),to(g.n),
         first(g.n,-1),next(g.arcs.size()),copy(g.n,-1) {}

    // Each repeatable triple contributes one mark on each axis. It can
    // increase count(i)-count(j) only if it contains i but does not contain j.
    void compare() {
        ++returns;
        int count[6]={}, can_gain[6]={};
        for (auto [j,p]:path) {
            auto& step=g.arcs[j];
            auto& e=w.edges[step.arc];
            if (e.number<0) continue;
            auto& d=w.m.disk[w.type[e.u]];
            auto& s=d.message(step.z).marks;
            auto& perm=w.m.group.p[p];
            for (int x:s) ++count[perm[x]];
            if (step.z<3) continue;
            int triple=0;
            for (int i=int(s.size())-3; i<int(s.size()); ++i) {
                int x=perm[s[i]];
                ++count[x];
                triple |= 1<<x;
            }
            for (int x=0; x<6; ++x) if (triple>>x&1) can_gain[x] |= 63^triple;
        }
        int a=count[0]+count[1];
        if (a!=count[2]+count[3] || a!=count[4]+count[5]) return;
        ++balanced;
        for (int i=0; i<6; ++i) for (int j=0; j<6; ++j)
            if (count[i]<count[j] && !(can_gain[i]>>j&1)) return;
        check(false,"multi-apex candidate passes both balance tests");
    }
    void walk(int u,int goal,int p,Cost cost) {
        ++visits;
        if (u==goal && p==0) {
            check(many,"underpaid face with zero or one apex");
            compare();
            return;  // no outgoing edge on layer two
        }
        if (!many) {
            // All continuation data are in the masked vertex and frame.
            auto& b=best[copy[u]][p];
            if (b<=cost) return;
            b=cost;
        }
        for (int j=first[u]; j>=0; j=next[j]) {
            auto& e=g.arcs[j];
            Cost q=cost+e.price;
            if (q+to[e.v]>=cap) continue;
            int r=w.m.group.product[p][w.frame(w.edges[e.arc],e.z)];
            if (many) path.emplace_back(j,p);
            walk(e.v,goal,r,q);
            if (many) path.pop_back();
        }
    }
    void exact(int s,int t,const vector<int>& arcs) {
        ++leaves;
        int k=0;
        copy[s]=k++;
        for (int j:arcs) {
            auto& e=g.arcs[j];
            next[j]=first[e.u];
            first[e.u]=j;
            if (copy[e.v]<0) copy[e.v]=k++;
        }
        if (!many) {
            best.resize(k);
            for (auto& a:best) a.fill(cap);
        }
        walk(s,t,0,0);
        copy[s]=-1;
        for (int j:arcs) {
            first[g.arcs[j].u]=-1;
            copy[g.arcs[j].v]=-1;
        }
    }
    using Roots=vector<pair<int,int>>;
    void divide(const Roots& pairs,const vector<int>& arcs) {
        if (pairs.empty() || arcs.empty()) return;
        for (int j:arcs) {
            auto& e=g.arcs[j];
            from[e.u]=from[e.v]=to[e.u]=to[e.v]=cap;
        }
        for (auto [s,t]:pairs) { from[t]=to[s]=cap; }
        for (auto [s,t]:pairs) { from[s]=to[t]=0; }
        bool changed=true;
        while (changed) {
            changed=false;
            for (int j:arcs) {
                auto& e=g.arcs[j];
                if (from[e.u]+e.price<from[e.v]) {
                    from[e.v]=from[e.u]+e.price;
                    changed=true;
                }
                if (to[e.v]+e.price<to[e.u]) {
                    to[e.u]=to[e.v]+e.price;
                    changed=true;
                }
            }
        }
        Roots keep;
        for (auto [s,t]:pairs) if (to[s]<cap && from[t]<cap) keep.emplace_back(s,t);
        if (keep.empty()) return;
        vector<int> live;
        for (int j:arcs) {
            auto& e=g.arcs[j];
            if (from[e.u]+e.price+to[e.v]<cap) live.push_back(j);
        }
        if (keep.size()==1) {
            exact(keep[0].first,keep[0].second,live);
        } else {
            auto mid=keep.begin()+keep.size()/2;
            divide(Roots(keep.begin(),mid),live);
            divide(Roots(mid,keep.end()),live);
        }
    }
    void run() {
        check(g.arcs.size()<(1u<<29),"arc index");
        vector<int> all(g.arcs.size());
        std::iota(all.begin(),all.end(),0);
        divide(g.pairs,all);
        cout<<"leaves "<<leaves<<", visits "<<visits;
        if (many) cout<<", identity returns "<<returns<<", balanced axes "<<balanced;
        cout<<", t="<<elapsed()<<endl;
    }
};

inline void faces(const Walks& w, Mode mode) {
    auto g=Masks(w,mode).network();
    Search(w,g,mode==Many).run();
}
}
