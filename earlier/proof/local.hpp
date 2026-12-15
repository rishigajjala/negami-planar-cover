#pragma once
#include "model.hpp"

namespace cover {
// A state at a port admits one list of tokens before it and one after it.
// Record them from the complete product of adjacent port states.
struct Around {
    vector<int> before,after;
    auto operator<=>(const Around&) const = default;
};
inline void distinct(vector<int>& v) {
    std::sort(v.begin(),v.end());
    v.erase(std::unique(v.begin(),v.end()),v.end());
    check(!v.empty(), "absent tokens");
}

inline void rectangles(const Model& m) {
    vector<Around> ports(m.states);
    for (int i=0; i<m.types; ++i) {
        int j=m.disk[i].next;
        for (int u=0; u<m.count[i]; ++u) for (int v=0; v<m.count[j]; ++v) {
            int h=m.corner(i,u,v);
            ports[m.off[i]+u].after.push_back(m.in[h]);
            ports[m.off[j]+v].before.push_back(m.out[h]);
        }
    }
    // Identical pairs of lists have identical tests.
    std::map<Around,int> unique;
    vector<int> rep(m.states);
    for (int u=0; u<m.states; ++u) {
        distinct(ports[u].before);
        distinct(ports[u].after);
        rep[u]=unique.emplace(ports[u],u).first->second;
    }
    std::set<pair<int,int>> pairs;
    for (auto t:m.link) pairs.emplace(rep[t.from],rep[t.to]);
    Cost total=0, worst=-infinity;
    for (auto [i,j]:pairs) {
        auto& p=ports[i];
        auto& q=ports[j];
        for (int a:p.before) for (int d:q.before) {
            Cost f=-infinity, g=-infinity;
            for (int b:q.after)  f=max(f,m.F(a,b)-m.G(d,b));
            for (int c:p.after)  g=max(g,m.F(d,c)-m.G(a,c));
            check(f+g<=0,"edge payment");
            worst=max(worst,f+g);
            total+=Cost(p.after.size())*Cost(q.after.size());
        }
    }
    cout<<"port pairs "<<pairs.size()<<" rectangles "<<total<<" max excess "<<worst<<endl;
}

inline void stars(const Model& m, bool brute=false) {
    Cost stars=0, checked=0;
    // Upper bound for an end when the token after the port is unknown.
    vector<Cost> cap(m.tokens,-infinity);
    for (int a=0; a<m.tokens; ++a) {
        for (int j=0; j<m.G.size[a]; ++j) cap[a]=max(cap[a],m.G(a,m.G.first[a]+j));
        check(cap[a]>-infinity, "missing end price");
    }
    vector<bool> seen(m.types);
    int n=0;
    for (int i=0; i<m.types; ++i) {
        if (seen[i]) continue;
        int j=m.disk[i].next, k=m.disk[j].next, l=m.disk[k].next;
        int degree=m.disk[i].degree;
        check((degree==3 && l==i) || (degree==4 && m.disk[l].next==i), "star length");
        seen[i]=seen[j]=seen[k]=seen[l]=true;
        n++;
        int A=m.count[i], B=m.count[j], C=m.count[k], E=m.count[l];
        if (degree==3) {
            check(m.disk[i].kind<8, "unexpected long bank");
            for (int a=0; a<A; ++a) for (int b=0; b<B; ++b) for (int c=0; c<C; ++c) {
                int h=m.corner(i,a,b), r=m.corner(j,b,c), s=m.corner(k,c,a);
                Cost q=m.pay(h,0)+m.pay(r,0)+m.pay(s,0);
                q+=m.end(h,r)+m.end(r,s)+m.end(s,h);
                check(q<=m.D,"three-port node");
                ++stars;
                ++checked;
            }
            continue;
        }
        vector<Cost> x(B), y(E), bound(E);
        int cases=m.disk[i].kind>=8 ? 6:1;
        for (int z=0; z<cases; ++z) {
            stars+=Cost(A)*B*C*E;
            for (int a=0; a<A; ++a) for (int c=0; c<C; ++c) {
                // Sum the two halves separately, with their internal ends.
                for (int b=0; b<B; ++b) {
                    int h=m.corner(i,a,b), r=m.corner(j,b,c);
                    x[b]=m.pay(h,z)+m.pay(r,z)+m.end(h,r);
                }
                Cost best=-infinity;
                for (int e=0; e<E; ++e) {
                    int s=m.corner(k,c,e), t=m.corner(l,e,a);
                    y[e]=m.pay(s,z)+m.pay(t,z)+m.end(s,t);
                    bound[e]=y[e]+cap[m.out[t]];
                    best=max(best,bound[e]);
                }
                for (int b=0; b<B; ++b) {
                    int h=m.corner(i,a,b), r=m.corner(j,b,c);
                    Cost upper=x[b]+cap[m.out[r]];
                    if (!brute && upper+best<=2*m.D) continue;
                    for (int e=0; e<E; ++e) {
                        if (!brute && upper+bound[e]<=2*m.D) continue;
                        int s=m.corner(k,c,e), t=m.corner(l,e,a);
                        check(x[b]+y[e]+m.end(r,s)+m.end(t,h)<=2*m.D,"four-port node");
                        ++checked;
                    }
                }
            }
        }
    }
    cout<<"oriented node types "<<n<<" star assignments "<<stars
        <<" explicit sums "<<checked<<endl;
}
}
