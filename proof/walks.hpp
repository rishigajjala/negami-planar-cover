#pragma once
#include "model.hpp"

namespace cover {

// Split each port state by its token. Even if a proposed walk uses several
// copies of the same state, the arcs carry precisely its side charges.
struct Walks {
    struct Arc {
        int u,v;              // an angle goes pre -> post, a transfer post -> pre
        int number;           // nonnegative for corner h, -1-j for raw link j
        Cost lower;           // least value over the phases and extension bits
    };
    const Model& m;
    vector<Arc> edges;
    int pre=0, vertices=0;
    vector<int> type;
    vector<Cost> potential;
    const Cost cap, gamma;
    explicit Walks(const Model& model):m(model),cap(2*m.D),gamma((cap+35)/36) {
        using Options=std::map<int,int>;
        vector<Options> left(m.states),right(m.states);
        auto copy=[&](Options& set,int token,int tag) {
            auto [it,inserted]=set.emplace(token,vertices);
            if (inserted) {
                type.push_back(tag);
                ++vertices;
            }
            check(type[it->second]==tag,"ambiguous vertex type");
            return it->second;
        };
        // Pre vertices use the token after the port, post vertices the token
        // before it. Keep the disk type of the angle, at both its vertices.
        edges.resize(m.angles);
        for (int i=0; i<m.types; ++i) {
            int j=m.disk[i].next;
            for (int a=0; a<m.count[i]; ++a) for (int b=0; b<m.count[j]; ++b) {
                int h=m.corner(i,a,b);
                int u=copy(left[m.off[i]+a],m.in[h],i);
                Cost low=m.base[h];
                if (m.disk[i].bank()) for (int r=1; r<6; ++r) low=min(low,m.pay(h,r));
                edges[h]={u,-1,h,low};
            }
        }
        pre=vertices;
        for (int i=0; i<m.types; ++i) {
            int j=m.disk[i].next;
            for (int a=0; a<m.count[i]; ++a) for (int b=0; b<m.count[j]; ++b) {
                int h=m.corner(i,a,b);
                edges[h].v=copy(right[m.off[j]+b],m.out[h],i);
            }
        }
        for (int j=0; j<int(m.link.size()); ++j) {
            const Link& e=m.link[j];
            for (auto [a,u]:right[e.from]) for (auto [b,v]:left[e.to])
                edges.push_back({u,v,-1-j,e.fee+m.F(a,b)});
        }
        cout<<"split graph "<<pre<<" + "<<vertices-pre<<" vertices, "
            <<edges.size()<<" arcs"<<endl;
        // Bellman relaxation, followed by an explicit check of all inequalities.
        potential.assign(vertices,0);
        for (int step=0; step<64; ++step) {
            bool changed=false;
            for (auto e:edges) {
                Cost t=potential[e.u]+e.lower-(e.number>=0?gamma:0);
                if (t<potential[e.v]) {
                    changed=true;
                    potential[e.v]=t;
                }
            }
            if (!changed) break;
        }
        for (Arc& e:edges) {
            e.lower+=potential[e.u]-potential[e.v];
            check(e.lower>=(e.number>=0?gamma:0), "angular potential");
        }
        cout<<"all corners at least "<<gamma<<", transfers nonnegative"<<endl;
    }

    Cost charge(const Arc& e,int z) const {
        if (e.number<0) return e.lower;
        return m.pay(e.number,z)+potential[e.u]-potential[e.v];
    }
    int frame(const Arc& e,int r) const {
        if (e.number<0) return m.link[-1-e.number].g;
        return m.disk[type[e.u]].message(r).exit;
    }
};
}
