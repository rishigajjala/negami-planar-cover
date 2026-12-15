// Modes 0,1 cover unmarked faces (without, with a bare edge). Modes 2-4
// cover one star with a maximum of 1,2,3 marks per corner. Mode 5 tracks
// two disjoint intervals and checks the necessary label counts.
using Masks = array<u64, 64>;
struct Relation {
    vector<Masks> fwd, bwd;
    vector<u64> inputs, outputs;
    Relation() : fwd(acts.size()), bwd(acts.size()), inputs(acts.size()), outputs(acts.size()) {}
    void add(int a, int x, int y) {
        int dest = check::apply[inverse[acts[a].frame]][y];
        fwd[a][x] |= u64(1) << dest;
        bwd[a][dest] |= u64(1) << x;
        inputs[a] |= u64(1) << x;
        outputs[a] |= u64(1) << dest;
    }
};
struct Rules {
    int mode;
    Relation normal, close;
    explicit Rules(int which) : mode(which) {
        for (int i = 0; i < int(acts.size()); i++) {
            const auto& a = acts[i];
            const auto& v = a.marks;
            int n = int(v.size());
            if (a.unmarked < 0) {
                for (int j = 0; j < 64; j++)
                    normal.add(i, j, j);
            } else if (mode < 2 && n == 0) {
                int set = a.unmarked;
                for (int j = 0; j < 64; j++) {
                    int combined = j | set;
                    if (mode == 1) {
                        normal.add(i, j, popcount(unsigned(combined)) >= 4 ? all : combined);
                    } else if (popcount(unsigned(set)) == 1) {
                        if (popcount(unsigned(j)) >= 4)
                            normal.add(i, j, all);
                        else if (!(j & set))
                            normal.add(i, j, combined);
                    }
                }
            } else if (mode >= 2 && mode <= 4 && n <= mode - 1) {
                int marks = 0;
                for (int c : v)
                    marks |= 1 << c;
                if (popcount(unsigned(marks)) == n)
                    for (int j = 0; j < 64; j++)
                        if (!(j & marks))
                            normal.add(i, j, j | marks);
            } else if (mode == 5) {
                int k = min(n, 3);
                int pre[4] = {}, suf[4] = {};
                for (int h = 1; h <= k; h++) {
                    pre[h] = pre[h - 1] | (1 << v[h - 1]);
                    suf[h] = suf[h - 1] | (1 << v[n - h]);
                    CHECK(popcount(unsigned(pre[h])) == h && popcount(unsigned(suf[h])) == h);
                }
                for (int h = 0; h <= k; h++)
                    normal.add(i, 0, suf[h]);
                if (n <= 3)
                    for (int j = 1; j < all; j++)
                        if (!(j & pre[n]) && (j | pre[n]) != all)
                            normal.add(i, j, j | pre[n]);
                for (int h = 1; h <= k; h++)
                    for (int s = 0; s <= k && h + s <= n; s++)
                        close.add(i, all ^ pre[h], suf[s]);
                if (a.extension)
                    CHECK(n >= 6);
            }
        }
    }
    bool eligible(const Edge& e) const {
        if (mode == 0 && e.source < splitClass) {
            const Type& t = types[vertexType[e.source]];
            if (t.left.kind != 'd' || t.right.kind != 'd')
                return false;
        }
        return normal.inputs[e.code] != 0;
    }
    vector<int> starts() const {
        vector<int> out;
        if (mode == 5) {
            vector<u64> boundary(vertexType.size());
            for (const auto& e : walkArcs)
                boundary[e.target] |= close.outputs[e.code];
            for (int i = 0; i < int(boundary.size()); i++)
                for (u64 s = boundary[i]; s; s &= s - 1)
                    out.push_back(i * 64 + countr_zero(s));
        } else {
            for (int u = 0; u < splitClass; u++) {
                const Type& t = types[vertexType[u]];
                const Action& a = acts[t.action[0]];
                if (mode == 0 && t.left.kind == 'd' && t.right.kind == 'd' && a.marks.empty())
                    out.push_back(u * 64);
                if (mode == 1 && (t.left.kind == 'b' || t.left.kind == 's') && a.marks.empty())
                    out.push_back(u * 64);
                if (mode >= 2 && int(a.marks.size()) == mode - 1)
                    out.push_back(u * 64);
            }
        }
        return out;
    }
};

struct Step {
    int dest;
    u32 cost;
    int code;
};
using Dist = vector<u32>;
struct Adj {
    vector<int> start;
    vector<Step> arrows;
    Adj(const Rules& rules, bool reversed) : start(vertexType.size() + 1) {
        for (const Edge& e : walkArcs)
            if (rules.eligible(e))
                ++start[(reversed ? e.target : e.source) + 1];
        partial_sum(start.begin(), start.end(), start.begin());
        vector<int> put = start;
        arrows.resize(start.back());
        for (const Edge& e : walkArcs)
            if (rules.eligible(e)) {
                int src = reversed ? e.target : e.source, dst = reversed ? e.source : e.target;
                arrows[put[src]++] = {dst, e.cost, e.code};
            }
    }
    // All the starting vertices used here are on the same side of W. Keep
    // a queue of changed masks per iteration, coalescing all relaxations.
    void relax(Dist& d, const vector<Masks>& relation) const {
        vector<int> q, next;
        vector<u8> active(d.size());
        for (int x = 0; x < int(d.size()); x++)
            if (d[x] < C)
                q.push_back(x);
        while (!q.empty()) {
            for (int x : q) {
                active[x] = 0;
                int u = x >> 6, m = x & 63;
                u32 du = d[x], budget = C - du;
                for (int j = start[u]; j < start[u + 1]; j++) {
                    auto e = arrows[j];
                    if (e.cost >= budget)
                        continue;
                    u32 value = du + e.cost;
                    for (u64 t = relation[e.code][m]; t; t &= t - 1) {
                        int dest = e.dest * 64 + countr_zero(t);
                        if (value < d[dest]) {
                            d[dest] = value;
                            if (!active[dest]) {
                                next.push_back(dest);
                                active[dest] = 1;
                            }
                        }
                    }
                }
            }
            q.swap(next);
            next.clear();
        }
    }
};
Dist oneClose(const Dist& d, const Relation& close, bool reversed) {
    Dist out(d.size(), C);
    for (const auto& e : walkArcs)
        for (u64 s = close.inputs[e.code]; s; s &= s - 1) {
            int m = countr_zero(s), u = e.source * 64 + m;
            for (u64 t = close.fwd[e.code][m]; t; t &= t - 1) {
                int v = e.target * 64 + countr_zero(t), a = reversed ? v : u, b = reversed ? u : v;
                if (d[a] < out[b] && e.cost < out[b] - d[a])
                    out[b] = d[a] + e.cost;
            }
        }
    return out;
}
struct ReachableMasks {
    vector<u32> minimum;
    vector<u64> finite;
    explicit ReachableMasks(const Dist& d) : minimum(d.size() / 64, C), finite(d.size() / 64) {
        for (int j = 0; j < int(d.size()); j++)
            if (d[j] < C) {
                minimum[j / 64] = min(minimum[j / 64], d[j]);
                finite[j / 64] |= u64(1) << (j & 63);
            }
    }
};
struct Initial {
    int mode, masked;
    vector<int> starts;
    vector<Edge> surviving; // Negative action codes indicate a closing step.
    explicit Initial(int which) : mode(which), masked(int(vertexType.size()) * 64) {
        Rules rules(which);
        starts = rules.starts();
        report("Mode ", mode, " begins with ", starts.size(), " possible starts.");
        Dist f(masked, C), b(masked, C), charge;
        for (int s : starts) {
            f[s] = 0;
            b[mode == 5 ? s : s + all] = 0;
        }
        {
            Adj forward(rules, false), backward(rules, true);
            if (mode == 5) {
                forward.relax(f, rules.normal.fwd);
                Dist I = oneClose(f, rules.close, false);
                report("Segment arrival bounds ready.");
                b = oneClose(b, rules.close, true);
                backward.relax(b, rules.normal.bwd);
                report("Segment departure bounds ready.");
                fill(f.begin(), f.end(), C);
                charge.assign(masked, C);
                for (int s : starts) {
                    f[s] = I[s] / 2;
                    charge[s] = b[s] / 2;
                }
                b = oneClose(charge, rules.close, true);
            }
            forward.relax(f, rules.normal.fwd);
            backward.relax(b, rules.normal.bwd);
        }
        report("Mode ", mode, " initial distances ready.");
        ReachableMasks p(f);
        auto screen = [&](const Dist& goal, const Relation& rule, bool closing) {
            ReachableMasks q(goal);
            for (const auto& e : walkArcs) {
                if (!closing && !rules.eligible(e))
                    continue;
                if (u64(p.minimum[e.source]) + e.cost + q.minimum[e.target] >= C)
                    continue;
                for (u64 s = p.finite[e.source] & rule.inputs[e.code]; s; s &= s - 1) {
                    int m = countr_zero(s), u = e.source * 64 + m;
                    if (f[u] >= C - e.cost)
                        continue;
                    u32 budget = C - e.cost - f[u];
                    for (u64 t = rule.fwd[e.code][m] & q.finite[e.target]; t; t &= t - 1) {
                        int v = e.target * 64 + countr_zero(t);
                        if (goal[v] < budget)
                            surviving.push_back({u, v, e.cost, closing ? ~e.code : e.code});
                    }
                }
            }
        };
        screen(b, rules.normal, false);
        if (mode == 5)
            screen(charge, rules.close, true);
        CHECK(surviving.size() <= numeric_limits<int>::max() / 2);
        report("Mode ", mode, " retained ", surviving.size(), " pre-layer arcs.");
    }
    template <typename Fn> void layered(Fn fn) const {
        for (const Edge& e : surviving) {
            if (mode != 5)
                fn(e.source, e.target, e.cost, e.code);
            else {
                int d = e.target + (e.code < 0 ? masked : 0);
                int code = e.code < 0 ? ~e.code : e.code;
                fn(e.source, d, e.cost, code);
                fn(e.source + masked, d + masked, e.cost, code);
            }
        }
    }
};
#include "closure.inc"
