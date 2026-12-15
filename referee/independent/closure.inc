// Intersect the source and goal tests recursively. Rows keep a surviving
// prefix of the original arc list. Bisection can therefore restore every
// parent's graph by resetting row ends, independent of arc order.
using Pair = pair<int,int>;
struct Slice {
    int first=0,last=0;
};
struct Corridor {
    vector<Step> steps;
    vector<Slice> row;
    void allocate() {
        int n=0;
        for(auto& r:row) {
            n+=r.last;
            r.first=r.last=n;
        }
        steps.resize(n);
    }
    void append(int x,int y,u32 cost,int code) { steps[--row[x].first]={y,cost,code}; }
    void trim(int u,u32 allowance,const Dist& to) {
        auto& range=row[u];
        int j=range.first;
        while(j<range.last) {
            auto& e=steps[j];
            if(e.cost>=allowance || to[e.dest]>=allowance-e.cost) {
                --range.last;
                swap(e,steps[range.last]);
            } else ++j;
        }
    }
};
struct Bounds {
    Dist d;
    vector<int> touched,q,next;
    vector<u8> enqueued;
    void size(int n) { d.assign(n,C); enqueued.assign(n,0); }
    void reset() {
        for(int x:touched) d[x]=C;
        touched.clear();
    }
    void solve(const Corridor& graph,const vector<Pair>& pairs,bool reverse) {
        CHECK(q.empty() && next.empty() && touched.empty());
        for(auto [s,t]:pairs) {
            int x=reverse?t:s;
            if(d[x]!=C) continue;
            d[x]=0; touched.push_back(x); q.push_back(x); enqueued[x]=1;
        }
        while(!q.empty()) {
            for(int x:q) {
                enqueued[x]=0;
                auto range=graph.row[x];
                u32 dx=d[x];
                for(int j=range.first;j<range.last;j++) {
                    auto e=graph.steps[j];
                    if(e.cost>=C-dx) continue;
                    u32 p=dx+e.cost;
                    int y=e.dest;
                    if(p<d[y]) {
                        if(d[y]==C) touched.push_back(y);
                        d[y]=p;
                        if(!enqueued[y]) { enqueued[y]=1; next.push_back(y); }
                    }
                }
            }
            q.swap(next); next.clear();
        }
    }
};
struct FrameStep {
    u64 counts,possible;
    int frame;
};
struct Closure {
    int mode;
    vector<Pair> roots;
    Corridor forward,backward;
    Bounds f,b;
    struct Undo { int vertex,oldOut,oldIn; };
    vector<Undo> undo;
    vector<array<FrameStep,ng>> lookup;
    Dist best;
    vector<int> changed;
    int goal=-1;
    i64 leaves=0,visits=0,returns=0,balanced=0,passes=0;
    explicit Closure(int which) : mode(which) {
        {
            Initial init(which);
            vector<int> id(init.masked*(mode==5?3:1),-1);
            int n=0;
            init.layered([&](int x,int y,u32,int) { id[x]=id[y]=0; });
            if(mode==5) {
                int sparse[3]={};
                for(int r=0;r<3;r++)
                    sparse[r]=int(count(id.begin()+r*init.masked,id.begin()+(r+1)*init.masked,0));
                report("Incident layer copies ",sparse[0],", ",sparse[1],", ",sparse[2],".");
                if(!sortedOrder) {
                    for(const auto& e:init.surviving) for(int r=0;r<3;r++)
                        id[e.source+r*init.masked]=id[e.target+r*init.masked]=0;
                    // Rebuild the close-target list in angle, z, prefix,
                    // suffix order. A prefix can be recovered from its
                    // incoming mask. The suffix length is the size of
                    // the outgoing mask, invariant under the frame.
                    init.starts.clear();
                    vector<u64> seen(vertexType.size());
                    for(size_t j=0;j<init.surviving.size();) {
                        if(init.surviving[j].code>=0) { j++; continue; }
                        const auto& e=init.surviving[j];
                        size_t end=j+1;
                        while(end<init.surviving.size()) {
                            const auto& y=init.surviving[end];
                            if(y.source/64!=e.source/64 || y.target/64!=e.target/64 || y.code!=e.code) break;
                            end++;
                        }
                        // One fixed pair of W endpoints determines one
                        // angle. The variable costs are already in z order.
                        auto sortkey=[](const Edge& x) {
                            return pair{6-popcount(unsigned(x.source&63)),popcount(unsigned(x.target&63))};
                        };
                        sort(init.surviving.begin()+j,init.surviving.begin()+end,
                             [&](const Edge& x,const Edge& y){return sortkey(x)<sortkey(y);});
                        for(;j<end;j++) {
                            int t=init.surviving[j].target;
                            u64 bit=u64(1)<<(t&63);
                            if(!(seen[t/64]&bit)) { init.starts.push_back(t); seen[t/64]|=bit; }
                        }
                    }
                }
            }
            for(int& v:id) if(v==0) v=n++;
            forward.row.resize(n); backward.row.resize(n);
            init.layered([&](int x,int y,u32,int) {
                forward.row[id[x]].last++;
                backward.row[id[y]].last++;
            });
            forward.allocate(); backward.allocate();
            init.layered([&](int x,int y,u32 w,int code) {
                forward.append(id[x],id[y],w,code);
                backward.append(id[y],id[x],w,code);
            });
            for(int s:init.starts) {
                int t=mode==5?s+init.masked*2:s+all;
                if(id[s]!=-1 && id[t]!=-1) roots.emplace_back(id[s],id[t]);
            }
            report("Mode ",mode," initial graph: ",n," vertices, ",forward.steps.size()," arcs, ",roots.size()," pairs.");
            CHECK(!roots.empty());
        }
        int n=int(forward.row.size());
        f.size(n); b.size(n);
        if(mode<5) best.assign(n*ng,C);
        // Ten-bit lanes cannot overflow: fewer than 36 angles, each with at
        // most 20 marks. Bit 6*i+j records availability of i without j.
        lookup.resize(acts.size());
        for(int a=0;a<int(acts.size());a++) for(int g=0;g<ng;g++) {
            const auto& action=acts[a];
            CHECK(action.marks.size()<=20);
            u64 count=0,possible=0;
            for(int c:action.marks) count+=u64(1)<<(10*group[g][c]);
            if(action.extension) {
                int set=0;
                for(size_t i=action.marks.size()-3;i<action.marks.size();i++) set|=1<<group[g][action.marks[i]];
                CHECK(popcount(unsigned(set))==3);
                for(int i=0;i<6;i++) if((set>>i)&1) possible|=u64(all^set)<<(6*i);
            }
            lookup[a][g]={count,possible,compose[g][action.frame]};
        }
    }
    void testCounts(u64 packed,u64 possible) {
        ++returns;
        CHECK(mode==5);
        int counts[6];
        for(int i=0;i<6;i++) counts[i]=int((packed>>(10*i))&1023);
        int pairs=counts[0]+counts[1];
        if(pairs!=counts[2]+counts[3] || pairs!=counts[4]+counts[5]) return;
        ++balanced;
        for(int i=0;i<6;i++) for(int j=0;j<6;j++)
            if(counts[i]<counts[j] && !(possible&(u64(1)<<(6*i+j)))) return;
        ++passes;
        throw runtime_error("A closed walk passed both extension tests.");
    }
    void paths(int u,u32 paid,int frame,u64 count,u64 possible,int depth) {
        ++visits;
        CHECK(depth<=72);
        if(mode<5) {
            int index=u*ng+frame;
            if(best[index]<=paid) return;
            if(best[index]==C) changed.push_back(index);
            best[index]=paid;
        }
        if(u==goal && frame==0) testCounts(count,possible);
        auto row=forward.row[u];
        u32 allowance=C-paid;
        for(int j=row.first;j<row.last;j++) {
            Step e=forward.steps[j];
            if(e.cost>=allowance || b.d[e.dest]>=allowance-e.cost) continue;
            FrameStep a=lookup[e.code][frame];
            paths(e.dest,paid+e.cost,a.frame,count+a.counts,possible|a.possible,depth+1);
        }
    }
    void visit(vector<Pair> pairs) {
        CHECK(!pairs.empty());
        f.solve(forward,pairs,false);
        b.solve(backward,pairs,true);
        auto keep=remove_if(pairs.begin(),pairs.end(),[&](Pair p) {
            return b.d[p.first]>=C || f.d[p.second]>=C;
        });
        pairs.erase(keep,pairs.end());
        if(pairs.size()<=1) {
            if(!pairs.empty()) {
                ++leaves;
                auto [s,t]=pairs.front();
                goal=t;
                paths(s,0,0,0,0,0);
                for(int x:changed) best[x]=C;
                changed.clear();
            }
            f.reset(); b.reset(); return;
        }
        size_t saved=undo.size();
        // Only rows on a feasible start-to-goal path need trimming. All
        // surviving endpoints pass this test. Every preserved edge from
        // such a row leads to another such row by the distance inequalities.
        for(int u:f.touched) if(f.d[u]<C-b.d[u]) {
            int p=forward.row[u].last,q=backward.row[u].last;
            forward.trim(u,C-f.d[u],b.d);
            backward.trim(u,C-b.d[u],f.d);
            if(forward.row[u].last!=p || backward.row[u].last!=q) undo.push_back({u,p,q});
        }
        f.reset(); b.reset();
        auto mid=pairs.begin()+pairs.size()/2;
        visit(vector<Pair>(pairs.begin(),mid));
        visit(vector<Pair>(mid,pairs.end()));
        while(undo.size()>saved) {
            auto e=undo.back(); undo.pop_back();
            forward.row[e.vertex].last=e.oldOut;
            backward.row[e.vertex].last=e.oldIn;
        }
    }
    void run() {
        visit(roots);
        report("Mode ",mode," completed: ",leaves," leaves, ",visits," path prefixes, ",returns,
               " identity returns, ",balanced," balanced, ",passes," through both tests.");
    }
};
void checkFaces(int mode) {
    Closure search(mode);
    search.run();
}
