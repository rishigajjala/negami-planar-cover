// Directed links and compact data from Appendix A.
struct Link {
    int i,j,g;
    int reverse=-1, state=-1;
    auto key() const { return tuple{i,j,g}; }
};
vector<Link> links;

int bare(const Port& p) {
    if(p.kind=='b') return p.ray[0];
    if(p.kind!='s') return -1;
    // XOR all six labels then remove this axis and the three known neighbors.
    int x=1 ^ p.site ^ (p.site^1);
    for(int a:p.ray) x^=a;
    return x;
}
bool compatible(const Port& p,const Port& q) {
    if(p.kind=='s'||p.kind=='b') return bare(p)==q.site && bare(q)==p.site;
    if(p.site!=q.site) return false;
    if(p.kind=='t'||p.kind=='l')
        return (p.kind=='t'?q.kind=='l':q.kind=='t') && p.ray==q.ray;
    if(p.kind!='d' || q.kind!='d' || p.bit==q.bit) return false;
    int m=3<<(p.site & ~1);
    for(int a:p.ray) m|=1<<a;
    for(int a:q.ray) m|=1<<a;
    return m==all;
}
void getLinks() {
    map<Port,int> pset;
    vector<int> ids;
    for(const auto& t:types) {
        auto [it,ok]=pset.emplace(t.left,int(pset.size()));
        ids.push_back(it->second);
    }
    int np=int(pset.size());
    vector<vector<int>> changes(np*np);
    for(const auto& [p,id]:pset) for(const auto& [q,jd]:pset) for(int g=0;g<ng;g++) {
        Port r=q; relabel(r,group[g]);
        if(compatible(p,r)) changes[id*np+jd].push_back(g);
    }
    for(int i=0;i<int(ids.size());i++) for(int j=0;j<int(ids.size());j++)
        for(int g:changes[ids[i]*np+ids[j]]) links.push_back({i,j,g});
    for(auto& l:links) {
        auto k=tuple{l.j,l.i,inverse[l.g]};
        auto it=lower_bound(links.begin(),links.end(),k,[](const Link& t,auto key){ return t.key()<key; });
        CHECK(it!=links.end() && it->key()==k);
        l.reverse=int(it-links.begin());
    }
    report(links.size()," compatible directed links over ",np," first ports.");
    CHECK(links.size()==841392);
}
struct Reader {
    ifstream file;
    explicit Reader(const char* path) : file(path,ios::binary) {
        static_assert(endian::native==endian::little && sizeof(int)==4);
        CHECK(file.good());
    }
    template<class T> vector<T> take(size_t n) {
        vector<T> v(n);
        CHECK(file.read(reinterpret_cast<char*>(v.data()),streamsize(n*sizeof(T))));
        return v;
    }
};
struct Payment {
    vector<u16> first, size;
    vector<int> offset, entries;
    void read(Reader& reader,int n) {
        first=reader.take<u16>(n); size=reader.take<u16>(n);
        int sum=0;
        for(int i=0;i<n;i++) {
            CHECK(int(first[i])+size[i]<=n);
            offset.push_back(sum);
            sum+=size[i];
        }
        entries=reader.take<int>(sum);
    }
    i64 operator()(int row,int col) const {
        int j=col-first[row];
        CHECK(unsigned(j)<size[row]);
        return entries[offset[row]+j];
    }
};
Payment F,G;
struct State {
    vector<int> in,out; // I at the start of a corner, O at the end of one
    int inID=0,outID=0,cls=-1;
    int pre(int a) const {
        auto it=find(in.begin(),in.end(),a);
        CHECK(it!=in.end()); return inID+int(it-in.begin());
    }
    int post(int a) const {
        auto it=find(out.begin(),out.end(),a);
        CHECK(it!=out.end()); return outID+int(it-out.begin());
    }
};
vector<State> states;
vector<int> baseState, baseAngle, baseVar, fee;
array<vector<int>,6> theta;
vector<u16> sizeOf, I,O;
vector<int> vertexType;
int splitClass=0;
struct Square {
    int ni,nj,ix,vx;
    bool variant;
    explicit Square(int i) : ni(sizeOf[i]),nj(sizeOf[types[i].successor]),ix(baseAngle[i]),vx(baseVar[i]),variant(types[i].variable()) {}
    int angle(int u,int v) const { return ix+u*nj+v; }
    i64 cost(int a,int z) const { return variant && z ? theta[z][vx+(a-ix)] : theta[0][a]; }
};
void readCharges(const char* path) {
    getLinks();
    Reader r(path);
    auto head=r.take<int>(3);
    CHECK(head[0]==0x50434331 && head[1]==D && head[2]==49897);
    sizeOf=r.take<u16>(types.size());
    int n=0,angles=0,vars=0;
    for(int i=0;i<int(types.size());i++) {
        CHECK(sizeOf[i]>0);
        baseState.push_back(n);
        baseAngle.push_back(angles);
        baseVar.push_back(vars);
        n+=sizeOf[i];
        int count=sizeOf[i]*sizeOf[types[i].successor];
        angles+=count;
        if(types[i].variable()) vars+=count;
    }
    report(n," states, ",angles," angles, ",vars," variable.");
    CHECK(n==98316 && angles==7512848 && vars==1180258);
    auto sigma=r.take<u16>(links.size());
    fee=r.take<int>(links.size());
    for(int j=0;j<int(links.size());j++) {
        Link& l=links[j];
        CHECK(sigma[j]<sizeOf[l.i] && links[l.reverse].reverse==j);
        CHECK(i64(fee[j])+fee[l.reverse]==0);
        l.state=baseState[l.i]+sigma[j];
    }
    O=r.take<u16>(angles);
    I=r.take<u16>(angles);
    for(int z=0;z<6;z++) theta[z]=r.take<int>(z?vars:angles);
    F.read(r,head[2]); G.read(r,head[2]);
    CHECK(r.file.tellg()==93009062 && r.file.peek()==EOF);
    report("Payments decoded. F has ",F.entries.size()," entries, G has ",G.entries.size(),". All opposite fees cancel.");
    states.resize(n);
    auto add=[](vector<int>& v,int item) {
        if(find(v.begin(),v.end(),item)==v.end()) v.push_back(item);
    };
    for(int i=0;i<int(types.size());i++) {
        int j=types[i].successor;
        Square a(i);
        for(int u=0;u<a.ni;u++) for(int v=0;v<a.nj;v++) {
            int x=a.angle(u,v);
            CHECK(I[x]<head[2] && O[x]<head[2]);
            add(states[baseState[i]+u].in,I[x]);
            add(states[baseState[j]+v].out,O[x]);
        }
    }
    for(int j=0;j<int(types.size());j++) for(int k=0;k<sizeOf[j];k++) {
        State& s=states[baseState[j]+k];
        CHECK(!s.in.empty() && !s.out.empty());
        sort(s.in.begin(),s.in.end());
        sort(s.out.begin(),s.out.end());
        s.inID=int(vertexType.size());
        vertexType.insert(vertexType.end(),s.in.size(),j);
    }
    splitClass=int(vertexType.size());
    for(int j=0;j<int(types.size());j++) for(int k=0;k<sizeOf[j];k++) {
        State& s=states[baseState[j]+k];
        s.outID=int(vertexType.size());
        vertexType.insert(vertexType.end(),s.out.size(),j);
    }
    CHECK(splitClass==138633 && int(vertexType.size())==2*splitClass);
}
void testLinks() {
    map<pair<vector<int>,vector<int>>,int> classes;
    vector<int> reference;
    for(int i=0;i<int(states.size());i++) {
        auto& s=states[i];
        auto [it,ok]=classes.emplace(pair{s.out,s.in},int(classes.size()));
        s.cls=it->second;
        if(ok) reference.push_back(i);
    }
    vector<pair<int,int>> tests;
    tests.reserve(links.size());
    for(const auto& l:links)
        tests.emplace_back(states[l.state].cls,states[links[l.reverse].state].cls);
    sort(tests.begin(),tests.end());
    tests.erase(unique(tests.begin(),tests.end()),tests.end());
    i64 maximum=numeric_limits<i64>::min(), n=0;
    for(auto [p,q]:tests) {
        const auto& x=states[reference[p]];
        const auto& y=states[reference[q]];
        for(int a:x.out) for(int c:x.in) for(int d:y.out) for(int b:y.in) {
            i64 excess=F(a,b)+F(d,c)-G(a,c)-G(d,b);
            CHECK(excess<=0);
            maximum=max(maximum,excess);
            ++n;
        }
    }
    report(tests.size()," pairs of token lists, ",n," quadruples. Maximum link excess ",maximum,".");
    CHECK(tests.size()==35683 && n==23747955 && maximum==0);
}
// Fix opposite states on a four-port disk. Each of the two intervening
// paths contributes two corner prices and one internal G payment. The only
// information visible outside the path is its two endpoint tokens, so take
// the exact maximum for each such pair (and count the whole fiber).
struct Arm {
    int first,last,multiplicity;
    i64 value;
};
void arms(vector<Arm>& tab,const Square& a,const Square& b,int i,int j,int z) {
    tab.clear();
    for(int k=0;k<a.nj;k++) {
        int u=a.angle(i,k),v=b.angle(k,j), x=I[u],y=O[v];
        i64 value=a.cost(u,z)+G(O[u],I[v])+b.cost(v,z);
        auto p=tab.begin();
        for(;p!=tab.end();++p) if(p->first==x && p->last==y) break;
        if(p==tab.end()) tab.push_back({x,y,1,value});
        else { p->value=max(p->value,value); p->multiplicity++; }
    }
}
void testNodes() {
    vector<bool> done(types.size());
    i64 n=0, evaluated=0, maximum=numeric_limits<i64>::min();
    int orbits=0;
    vector<Arm> left,right;
    for(int i=0;i<int(types.size());i++) if(!done[i]) {
        ++orbits;
        int degree=types[i].degree;
        vector<Square> t;
        i64 terms=1;
        int next=i;
        for(int k=0;k<degree;k++) {
            done[next]=true;
            t.emplace_back(next);
            terms*=sizeOf[next];
            next=types[next].successor;
        }
        CHECK(next==i);
        int choices=types[i].k>=8?6:1;
        for(int z=0;z<choices;z++) {
            i64 counted=0;
            i64 high=numeric_limits<i64>::min();
            for(int x=0;x<t[0].ni;x++) for(int y=0;y<t[2].ni;y++) {
                arms(left,t[0],t[1],x,y,z);
                if(degree==4) arms(right,t[2],t[3],y,x,z);
                else {
                    int k=t[2].angle(y,x);
                    right={{I[k],O[k],1,t[2].cost(k,z)}};
                }
                for(const auto& a:left) for(const auto& b:right) {
                    i64 total=a.value+b.value+G(a.last,b.first)+G(b.last,a.first);
                    high=max(high,total);
                    counted+=i64(a.multiplicity)*b.multiplicity;
                    evaluated++;
                }
            }
            CHECK(counted==terms && high<=(degree-2)*D);
            maximum=max(maximum,high-(degree-2)*D);
            n+=counted;
        }
    }
    report(orbits," disk orbits, ",n," assignments via ",evaluated," token pairs. Maximum budget excess ",maximum,".");
    CHECK(orbits==346 && n==40382557016LL);
}
void localChecks() { testLinks(); testNodes(); }

template<typename Emit> void everyArc(Emit emit) {
    array<i64,6> prices{};
    for(int i=0;i<int(types.size());i++) {
        const auto& t=types[i];
        const auto& codes=t.action;
        Square a(i);
        for(int u=0;u<a.ni;u++) for(int v=0;v<a.nj;v++) {
            int h=a.angle(u,v);
            int x=states[baseState[i]+u].pre(I[h]);
            int y=states[baseState[t.successor]+v].post(O[h]);
            for(int z=0;z<int(codes.size());z++) prices[z]=a.cost(h,z);
            emit(x,y,prices.data(),codes.data(),int(codes.size()));
        }
    }
    array<int,ng> ids{};
    for(int g=0;g<ng;g++) ids[g]=actIDs.at({g,-1,{},false});
    for(int j=0;j<int(links.size());j++) {
        const auto& l=links[j];
        const auto& t=states[l.state];
        const auto& s=states[links[l.reverse].state];
        for(int a:t.out) for(int b:s.in) {
            prices[0]=F(a,b)+i64(fee[j]);
            emit(t.post(a),s.pre(b),prices.data(),&ids[l.g],1);
        }
    }
}
struct Edge {
    int source,target;
    u32 cost;
    int code;
};
vector<Edge> walkArcs;
void makeWalks() {
    struct Lower { int u,v; i64 weight; };
    vector<Lower> minimum;
    minimum.reserve(9058688);
    vector<u8> visited(splitClass);
    everyArc([&](int x,int y,const i64* p,const int*,int n) {
        CHECK((x<splitClass)!=(y<splitClass));
        if(x<splitClass && !visited[x]) { preOrder.push_back(x); visited[x]=1; }
        i64 floor=(x<splitClass?gamma:0);
        minimum.push_back({x,y,*min_element(p,p+n)-floor});
    });
    CHECK(minimum.size()==9058688 && int(preOrder.size())==splitClass);
    if(sortedOrder) sort(preOrder.begin(),preOrder.end());
    vector<i64> pot(vertexType.size(),0);
    int rounds=0;
    bool changed=true;
    while(changed) {
        ++rounds;
        CHECK(rounds<=64);
        changed=false;
        for(auto e:minimum) {
            i64 candidate=pot[e.u]+e.weight;
            if(candidate<pot[e.v]) { pot[e.v]=candidate; changed=true; }
        }
    }
    for(auto e:minimum) CHECK(pot[e.u]+e.weight>=pot[e.v]);
    report(vertexType.size()," walk vertices, ",minimum.size()," base arcs. Potentials in ",rounds," passes.");
    vector<Lower>().swap(minimum);
    walkArcs.reserve(14959978);
    i64 emitted=0;
    everyArc([&](int x,int y,const i64* p,const int* codes,int n) {
        for(int z=0;z<n;z++) {
            i64 price=p[z]+pot[x]-pot[y];
            CHECK(price>=(x<splitClass?gamma:0));
            if(price<C) walkArcs.push_back({x,y,u32(price),codes[z]});
            emitted++;
        }
    });
    report(emitted," individual prices, ",walkArcs.size()," below threshold.");
    CHECK(emitted==9058688+5*1180258);
    // The mask tests below need only the reduced graph, the words and the frames.
    links={}; states={}; fee={}; I={}; O={}; theta={}; F={}; G={};
}
