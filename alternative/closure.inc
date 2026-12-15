// Intersect the source and goal tests recursively. Rows keep a surviving
// prefix of the original arc list. Bisection can therefore restore every
// parent's graph by resetting row ends, independent of arc order.
using Pair = pair<int, int>;
struct Slice {
    int first = 0, last = 0;
};
struct Corridor {
    vector<Step> steps;
    vector<Slice> row;
    void allocate() {
        int n = 0;
        for (auto& r : row) {
            n += r.last;
            r.first = r.last = n;
        }
        steps.resize(n);
    }
    void append(int x, int y, u32 cost, int code) { steps[--row[x].first] = {y, cost, code}; }
    void trim(int u, u32 allowance, const Dist& to) {
        auto& range = row[u];
        int j = range.first;
        while (j < range.last) {
            auto& e = steps[j];
            if (e.cost >= allowance || to[e.dest] >= allowance - e.cost) {
                --range.last;
                swap(e, steps[range.last]);
            } else
                ++j;
        }
    }
};
struct Bounds {
    Dist d;
    vector<int> touched, q, next;
    vector<u8> enqueued;
    void size(int n) {
        d.assign(n, C);
        enqueued.assign(n, 0);
    }
    void reset() {
        for (int x : touched)
            d[x] = C;
        touched.clear();
    }
    void solve(const Corridor& graph, const vector<Pair>& pairs, bool reverse) {
        CHECK(q.empty() && next.empty() && touched.empty());
        for (auto [s, t] : pairs) {
            int x = reverse ? t : s;
            if (d[x] != C)
                continue;
            d[x] = 0;
            touched.push_back(x);
            q.push_back(x);
            enqueued[x] = 1;
        }
        while (!q.empty()) {
            for (int x : q) {
                enqueued[x] = 0;
                auto range = graph.row[x];
                u32 dx = d[x];
                for (int j = range.first; j < range.last; j++) {
                    auto e = graph.steps[j];
                    if (e.cost >= C - dx)
                        continue;
                    u32 p = dx + e.cost;
                    int y = e.dest;
                    if (p < d[y]) {
                        if (d[y] == C)
                            touched.push_back(y);
                        d[y] = p;
                        if (!enqueued[y]) {
                            enqueued[y] = 1;
                            next.push_back(y);
                        }
                    }
                }
            }
            q.swap(next);
            next.clear();
        }
    }
};
// If a pair meets every available triple, 3 times its total count
// cannot decrease relative to the total length under any extension.
constexpr int everyPair = (1 << 15) - 1;
struct FrameStep {
    u64 counts;
    int hits, frame;
};
struct Entry {
    u64 counts;
    int vertex, frame, hits;
    int goal = -1;
    u32 cost;
};
struct Closure {
    int mode;
    vector<Pair> roots;
    Corridor forward, backward;
    Bounds f, b;
    struct Undo {
        int vertex, oldOut, oldIn;
    };
    vector<Undo> undo;
    vector<array<FrameStep, ng>> lookup;
    Dist best;
    vector<int> changed;
    int goal = -1;
    i64 leaves = 0, visits = 0, returns = 0;
    static constexpr int hashBits = 18;
    vector<Entry> cache;
    explicit Closure(int which) : mode(which) {
        {
            Initial init(which);
            vector<int> id(init.masked * (mode == 5 ? 3 : 1), -1);
            int n = 0;
            init.layered([&](int x, int y, u32, int) { id[x] = id[y] = 0; });
            for (int& v : id)
                if (v == 0)
                    v = n++;
            forward.row.resize(n);
            backward.row.resize(n);
            init.layered([&](int x, int y, u32, int) {
                forward.row[id[x]].last++;
                backward.row[id[y]].last++;
            });
            forward.allocate();
            backward.allocate();
            init.layered([&](int x, int y, u32 w, int code) {
                forward.append(id[x], id[y], w, code);
                backward.append(id[y], id[x], w, code);
            });
            for (int s : init.starts) {
                int t = mode == 5 ? s + init.masked * 2 : s + all;
                if (id[s] != -1 && id[t] != -1)
                    roots.emplace_back(id[s], id[t]);
            }
            report("Mode ", mode, " initial graph: ", n, " vertices, ", forward.steps.size(),
                   " arcs, ", roots.size(), " pairs.");
            CHECK(!roots.empty());
        }
        int n = int(forward.row.size());
        f.size(n);
        b.size(n);
        if (mode < 5)
            best.assign(n * ng, C);
        else
            cache.resize(1 << hashBits);
        // Ten-bit lanes cannot overflow: fewer than 36 angles, each with at
        // most 20 marks. The low 15 hit bits index unordered pairs.
        lookup.resize(acts.size());
        for (int a = 0; a < int(acts.size()); a++)
            for (int g = 0; g < ng; g++) {
                const auto& action = acts[a];
                CHECK(action.marks.size() <= 20);
                u64 count = 0;
                int hits = everyPair;
                for (int c : action.marks)
                    count += u64(1) << (10 * group[g][c]);
                if (action.extension) {
                    int set = 0;
                    for (size_t i = action.marks.size() - 3; i < action.marks.size(); i++)
                        set |= 1 << group[g][action.marks[i]];
                    CHECK(popcount(unsigned(set)) == 3);
                    int bit = 1;
                    for (int i = 0; i < 6; i++)
                        for (int j = i + 1; j < 6; j++) {
                            if (!(set & ((1 << i) | (1 << j))))
                                hits ^= bit;
                            bit *= 2;
                        }
                }
                lookup[a][g] = {count, hits, compose[g][action.frame]};
            }
    }
    void testCounts(u64 packed, int hits) {
        ++returns;
        if (mode != 5)
            throw runtime_error("Underpaid identity return in mode " + to_string(mode));
        int counts[6], total = 0;
        for (int i = 0; i < 6; i++) {
            counts[i] = int((packed >> (10 * i)) & 1023);
            total += counts[i];
        }
        int bit = 1;
        for (int i = 0; i < 6; i++)
            for (int j = i + 1; j < 6; j++) {
                if ((hits & bit) && 3 * (counts[i] + counts[j]) > total)
                    return;
                bit *= 2;
            }
        throw runtime_error("Underpaid return passed the hitting-pair test.");
    }
    void paths(int u, u32 paid, int frame, u64 count, int hits, int depth) {
        ++visits;
        CHECK(depth <= 72);
        if (mode < 5) {
            int index = u * ng + frame;
            if (best[index] <= paid)
                return;
            if (best[index] == C)
                changed.push_back(index);
            best[index] = paid;
        } else {
            // A collision only evicts an entry. Pruning requires full equality,
            // including the fixed endpoint (each goal has a unique start).
            u64 hash = count ^ (count >> 29) ^ u64((u * ng + frame) * u64(314159) + hits);
            Entry& e = cache[(hash * 0x9e3779b97f4a7c15ULL) >> (64 - hashBits)];
            if (e.goal == goal && e.vertex == u && e.frame == frame && e.counts == count &&
                e.hits == hits && e.cost <= paid)
                return;
            e = {count, u, frame, hits, goal, paid};
        }
        if (u == goal && frame == 0)
            testCounts(count, hits);
        auto row = forward.row[u];
        u32 allowance = C - paid;
        for (int j = row.first; j < row.last; j++) {
            Step e = forward.steps[j];
            if (e.cost >= allowance || b.d[e.dest] >= allowance - e.cost)
                continue;
            FrameStep a = lookup[e.code][frame];
            paths(e.dest, paid + e.cost, a.frame, count + a.counts, hits & a.hits, depth + 1);
        }
    }
    void visit(vector<Pair> pairs) {
        CHECK(!pairs.empty());
        f.solve(forward, pairs, false);
        b.solve(backward, pairs, true);
        auto keep = remove_if(pairs.begin(), pairs.end(),
                              [&](Pair p) { return b.d[p.first] >= C || f.d[p.second] >= C; });
        pairs.erase(keep, pairs.end());
        if (pairs.size() <= 1) {
            if (!pairs.empty()) {
                ++leaves;
                auto [s, t] = pairs.front();
                goal = t;
                paths(s, 0, 0, 0, everyPair, 0);
                for (int x : changed)
                    best[x] = C;
                changed.clear();
            }
            f.reset();
            b.reset();
            return;
        }
        size_t saved = undo.size();
        // Only rows on a feasible start-to-goal path need trimming. All
        // surviving endpoints pass this test. Every preserved edge from
        // such a row leads to another such row by the distance inequalities.
        for (int u : f.touched)
            if (f.d[u] < C - b.d[u]) {
                int p = forward.row[u].last, q = backward.row[u].last;
                forward.trim(u, C - f.d[u], b.d);
                backward.trim(u, C - b.d[u], f.d);
                if (forward.row[u].last != p || backward.row[u].last != q)
                    undo.push_back({u, p, q});
            }
        f.reset();
        b.reset();
        auto mid = pairs.begin() + pairs.size() / 2;
        visit(vector<Pair>(pairs.begin(), mid));
        visit(vector<Pair>(mid, pairs.end()));
        while (undo.size() > saved) {
            auto e = undo.back();
            undo.pop_back();
            forward.row[e.vertex].last = e.oldOut;
            backward.row[e.vertex].last = e.oldIn;
        }
    }
    void run() {
        visit(roots);
        report("Mode ", mode, " completed: ", leaves, " leaves, ", visits, " path prefixes, ",
               returns, " identity returns, no violations.");
    }
};
void checkFaces(int mode) {
    Closure search(mode);
    search.run();
}
