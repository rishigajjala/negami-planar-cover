#pragma once
#include "walks.hpp"
#include <deque>
namespace cover {
namespace simple {
using U = std::uint32_t;
using Bits = std::uint64_t;
using Dist = vector<U>;
inline Bits bit(int m) {
    return Bits(1) << m;
}
inline int take(Bits& s) {
    int m = std::countr_zero(s);
    s &= s - 1;
    return m;
}

// A mask is always in the source coordinates of the next step.
struct Relation {
    Bits source = 0, target = 0, row[64]{};
    void add(int u, int v) {
        source |= bit(u);
        target |= bit(v);
        row[u] |= bit(v);
    }
};
struct Update {
    int frame;
    Bits count = 0;      // six ten-bit lanes
    unsigned missed = 0; // bit x*(x-1)/2+y for a pair missed by a period
};
struct Rule {
    Relation normal, reverse, close;
    int priority = 0;
    Update step[48]{};
    Rule(const Group& group, int mode, int g, vector<int> marks, bool periodic,
         const vector<int>& word, bool bare, bool rim) {
        if (periodic) {
            check(marks.size() >= 3, "short bank");
            auto original = marks;
            marks.insert(marks.end(), original.end() - 3, original.end());
        }
        int n = int(marks.size());
        check(n <= 20, "mark count");
        priority = mode == 1 ? n : mode == 0 && bare;
        for (int j = 3; j < n; ++j)
            check(marks[j] == marks[j - 3], "period");
        for (int p = 0; p < 48; ++p) {
            auto& a = step[p];
            a.frame = group.product[p][g];
            for (int x : marks)
                a.count += bit(10 * group.p[p][x]);
            if (periodic) {
                int triple = 0;
                for (int j = n - 3; j < n; ++j)
                    triple |= 1 << group.p[p][marks[j]];
                check(std::popcount(unsigned(triple)) == 3, "triple");
                for (int x = 0; x < 6; ++x)
                    for (int y = 0; y < x; ++y)
                        if (!(triple >> x & 1) && !(triple >> y & 1))
                            a.missed |= 1u << (x * (x - 1) / 2 + y);
            }
        }
        auto add = [&](int x, int m, bool done) {
            int y = group.mask[group.inverse[g]][m];
            if (done)
                close.add(x, y);
            else {
                normal.add(x, y);
                reverse.add(y, x);
            }
        };
        if (!mode) {
            if (n)
                return;
            if (rim)
                check(word.size() == 1, "rim letter");
            for (int u = 0; u < 64; ++u) {
                int v = u;
                for (int x : word)
                    v |= 1 << x;
                add(u, std::popcount(unsigned(v)) >= 4 ? 63 : v, false);
            }
            if (bare || rim)
                add(63, 0, true);
            return;
        }
        // Read the marked letters literally, skipping only outside a
        // selected interval. The single-apex case has no skipped letters.
        for (int u = 0; u < 63; ++u) {
            auto scan = [&](auto&& self, int j, int mask, bool closed) -> void {
                if (j == n) {
                    add(u, mask, closed);
                    return;
                }
                if (mode == 2 && !mask)
                    self(self, j + 1, 0, closed);
                int a = 1 << marks[j];
                if (a & mask)
                    return;
                bool end = (mask | a) == 63;
                check(!(closed && end), "two closes in one corner");
                if (mode == 1 && end && j + 1 < n)
                    return;
                self(self, j + 1, end ? 0 : mask | a, closed || end);
            };
            scan(scan, 0, u, false);
        }
    }
};
struct Arc {
    int u, v;
    U w;
    int action;
};
struct Product {
    const Walks& W;
    const int mode, n;
    const U C;
    vector<Rule> rule;
    vector<Arc> raw, arcs;
    vector<int> head[2], next[2], roots, rank;
    int size = 0;
    Product(const Walks& w, int k) : W(w), mode(k), n(w.vertices), C(U(w.cap)) {
        check(w.cap > 0 && w.cap < (Cost(1) << 32), "cap");
        auto& m = w.m;
        vector<int> id(m.types);
        for (int i = 0; i < m.types; ++i) {
            auto& d = m.disk[i];
            id[i] = int(rule.size());
            bool rim = d.first.type == 'd' && m.disk[d.next].first.type == 'd';
            for (int z = 0; z < (d.bank() ? 6 : 1); ++z) {
                auto& a = d.message(z);
                rule.emplace_back(m.group, k, a.exit, a.marks, z >= 3, a.word, false, rim);
            }
        }
        int first = int(rule.size());
        for (int g = 0; g < 48; ++g)
            for (bool bare : {false, true})
                rule.emplace_back(m.group, k, g, vector<int>{}, false, vector<int>{}, bare, false);
        raw.reserve(w.edges.size() + w.prices.size() - m.angles);
        for (auto& e : w.edges) {
            bool link = e.number < 0;
            int a = link ? first + 2 * w.frame(e, 0) + m.disk[m.link[-1 - e.number].i].first.spare()
                         : id[w.type[e.u]];
            for (int z = 0; z < (!link && m.disk[w.type[e.u]].bank() ? 6 : 1); ++z) {
                if (!rule[a + z].normal.source && !rule[a + z].close.source)
                    continue;
                Cost x = w.charge(e, z);
                if (x < C)
                    raw.push_back({e.u, e.v, U(x), a + z});
            }
        }
        for (int r = 0; r < 2; ++r) {
            head[r].assign(n, -1);
            next[r].resize(raw.size());
        }
        for (int i = int(raw.size()) - 1; i >= 0; --i) {
            auto e = raw[i];
            next[0][i] = head[0][e.u];
            head[0][e.u] = i;
            next[1][i] = head[1][e.v];
            head[1][e.v] = i;
        }
    }
    // Queue a vertex of W once for all changed masks.
    void relax(Dist& d, int r) const {
        vector<Bits> todo(n);
        std::deque<int> q;
        for (int x = 0; x < n; ++x) {
            for (int m = 0; m < 64; ++m)
                if (d[64 * x + m] < C)
                    todo[x] |= bit(m);
            if (todo[x])
                q.push_back(x);
        }
        while (!q.empty()) {
            int x = q.front();
            q.pop_front();
            Bits active = todo[x];
            todo[x] = 0;
            for (int i = head[r][x]; i >= 0; i = next[r][i]) {
                auto e = raw[i];
                auto& a = rule[e.action];
                auto& t = r ? a.reverse : a.normal;
                int y = r ? e.u : e.v;
                for (Bits h = active & t.source; h;) {
                    int m = take(h);
                    U p = d[64 * x + m];
                    if (p >= C - e.w)
                        continue;
                    for (Bits s = t.row[m]; s;) {
                        int k = take(s);
                        U& z = d[64 * y + k];
                        if (p + e.w >= z)
                            continue;
                        z = p + e.w;
                        if (!todo[y])
                            q.push_back(y);
                        todo[y] |= bit(k);
                    }
                }
            }
        }
    }
    Dist afterClose(const Dist& d, bool reverse) const {
        Dist out(n * 64, C);
        for (auto e : raw) {
            auto& t = rule[e.action].close;
            for (Bits s = t.source; s;) {
                int m = take(s), x = 64 * e.u + m;
                for (Bits h = t.row[m]; h;) {
                    int y = 64 * e.v + take(h);
                    U a = d[reverse ? y : x];
                    U& b = out[reverse ? x : y];
                    if (a < C - e.w)
                        b = min(b, a + e.w);
                }
            }
        }
        return out;
    }
    void build() {
        int L = mode == 2 ? 2 : 1;
        Dist f[2], b[3];
        b[L].assign(n * 64, C);
        for (auto e : raw)
            for (Bits s = rule[e.action].close.target; s;)
                b[L][64 * e.v + take(s)] = 0;
        for (int i = 0; i < L; ++i) {
            f[i] = i ? afterClose(f[i - 1], false) : b[L];
            b[L - i - 1] = afterClose(b[L - i], true);
            relax(f[i], 0);
            relax(b[L - i - 1], 1);
        }
        vector<Bits> finite(n), used(n);
        for (int x = 0; x < n; ++x)
            for (int m = 0; m < 64; ++m)
                if (f[0][64 * x + m] < C - b[0][64 * x + m])
                    finite[x] |= bit(m);
        // All arrivals at a W vertex agree on whether the preceding
        // step is an eligible root for a cyclic rotation. Among such
        // rotations try the largest priority first, breaking ties by id.
        vector<int> priority(n, -1);
        if (L == 1)
            for (auto e : raw) {
                int a = rule[e.action].priority;
                int value = a ? a * n - e.v : 0;
                check(priority[e.v] < 0 || priority[e.v] == value, "ambiguous arrival");
                priority[e.v] = value;
            }
        vector<int> code(n * 64, -1);
        auto id = [&](int x) {
            if (code[x] < 0) {
                code[x] = size;
                size += L + 1;
                if (L == 1)
                    rank.insert(rank.end(), 2, max(0, priority[x / 64]));
            }
            return code[x];
        };
        for (auto e : raw)
            for (int j = 0; j < 2; ++j) {
                auto& a = rule[e.action];
                auto& t = j ? a.close : a.normal;
                for (Bits s = t.source & finite[e.u]; s;) {
                    int m = take(s), u = 64 * e.u + m;
                    if (f[0][u] >= C - e.w)
                        continue;
                    for (Bits h = t.row[m]; h;) {
                        int k = take(h), v = 64 * e.v + k;
                        // Each cyclic rotation at a selected close must pass.
                        bool ok = true;
                        for (int i = 0; i < L; ++i)
                            if (Cost(f[i][u]) + e.w + b[i + j][v] >= C)
                                ok = false;
                        if (!ok)
                            continue;
                        int x = id(u), y = id(v);
                        for (int i = 0; i < L; ++i) {
                            // One of the two segments costs less than C/2.
                            if (L == 2 && !i && Cost(f[0][u]) + e.w + b[1 + j][v] >= C / 2)
                                continue;
                            arcs.push_back({x + i, y + i + j, e.w, e.action});
                        }
                        if (j && !(used[e.v] & bit(k))) {
                            used[e.v] |= bit(k);
                            if (b[0][v] < C && (L == 1 || b[1][v] < C / 2))
                                roots.push_back(y);
                        }
                    }
                }
            }
        if (L == 1)
            std::stable_sort(roots.begin(), roots.end(),
                             [&](int a, int b) { return rank[a] > rank[b]; });
        cout << "mode " << mode << ", vertices " << size << ", steps " << arcs.size() << ", pairs "
             << roots.size() << ", t=" << elapsed() << endl;
    }
};
struct Search {
    Product& p;
    const U C;
    const int L;
    Dist f, b;
    vector<int> first, next;
    Cost leaves = 0, visits = 0, returns = 0, hits = 0;
    // A collision can evict a record. Only a match on every field of
    // the key permits discarding the more expensive prefix.
    struct Record {
        Bits count = 0;
        int goal = -1, u = -1;
        unsigned flags = 0;
        U paid = 0;
    };
    vector<Record> cache;
    explicit Search(Product& a)
        : p(a), C(a.C), L(p.mode == 2 ? 2 : 1), f(p.size), b(p.size), first(p.size, -1),
          cache(1u << 19) {}
    void test(Bits count, unsigned missed) {
        ++returns;
        int c[6], N = 0;
        for (int x = 0; x < 6; ++x)
            N += (c[x] = int((count >> (10 * x)) & 1023));
        for (int x = 0; x < 6; ++x)
            for (int y = 0; y < x; ++y)
                if (!(missed >> (x * (x - 1) / 2 + y) & 1) && 3 * (c[x] + c[y]) > N)
                    return;
        check(false, "underpaid closed walk passes all pair tests");
    }
    void walk(int u, int goal, U paid, int g, Bits count, unsigned missed) {
        ++visits;
        if (u == goal && !g) {
            check(L == 2, "underpaid return with zero or one apex");
            test(count, missed);
            return;
        }
        unsigned flags = (missed << 6) | unsigned(g);
        Bits h = (count + 0x9e3779b97f4a7c15ULL * unsigned(u)) ^ (0x243f6a8885a308d3ULL * flags);
        auto& r = cache[((h ^ (h >> 27)) * 0x3c79ac492ba7b653ULL) >> (64 - 19)];
        if (r.goal == goal && r.u == u && r.flags == flags && r.count == count && r.paid <= paid) {
            ++hits;
            return;
        }
        r = {count, goal, u, flags, paid};
        for (int i = first[u]; i >= 0; i = next[i]) {
            auto e = p.arcs[i];
            if (Cost(paid) + e.w + b[e.v] >= C)
                continue;
            if (L == 2 && u % 3 == 0 && paid + e.w >= C / 2)
                continue;
            auto a = p.rule[e.action].step[g];
            walk(e.v, goal, paid + e.w, a.frame, count + a.count, missed | a.missed);
        }
    }
    // Keep the satisfying arcs at the front. The explicit order of swaps
    // makes the reference path counts independent of the standard library.
    template <class Test> int retain(int n, Test good) {
        auto& a = p.arcs;
        int i = 0;
        while (i < n) {
            if (good(a[i])) {
                ++i;
                continue;
            }
            do {
                --n;
            } while (i < n && !good(a[n]));
            if (i < n)
                std::swap(a[i++], a[n]);
        }
        return i;
    }
    void divide(vector<int> s, int n) {
        if (s.empty() || !n)
            return;
        auto& a = p.arcs;
        if (L == 1) {
            int limit = p.rank[s[0]];
            n = retain(n, [&](const Arc& e) { return p.rank[e.v] <= limit; });
        }
        for (int i = 0; i < n; ++i) {
            auto e = a[i];
            f[e.u] = f[e.v] = b[e.u] = b[e.v] = C;
        }
        for (int x : s)
            f[x + L] = b[x] = C;
        for (int x : s)
            f[x] = b[x + L] = 0;
        bool changed = true;
        while (changed) {
            changed = false;
            for (int i = 0; i < n; ++i) {
                auto e = a[i];
                U x = f[e.u], y = b[e.v];
                if (Cost(x) + e.w < f[e.v]) {
                    f[e.v] = x + e.w;
                    changed = true;
                }
                if (Cost(y) + e.w < b[e.u]) {
                    b[e.u] = y + e.w;
                    changed = true;
                }
            }
        }
        s.erase(
            std::remove_if(s.begin(), s.end(), [&](int x) { return b[x] >= C || f[x + L] >= C; }),
            s.end());
        if (s.empty())
            return;
        // Recursion may reorder the retained prefix, preserving its set
        // of arcs for the sibling. Never overwrite the rejected suffix.
        int m = retain(n, [&](const Arc& e) {
            if (L == 2 && e.u % 3 == 0 && Cost(f[e.u]) + e.w >= C / 2)
                return false;
            return Cost(f[e.u]) + e.w + b[e.v] < C;
        });
        if (s.size() > 1) {
            auto mid = s.begin() + s.size() / 2;
            divide(vector<int>(s.begin(), mid), m);
            divide(vector<int>(mid, s.end()), m);
            return;
        }
        ++leaves;
        next.resize(m);
        for (int i = 0; i < m; ++i) {
            int x = a[i].u;
            next[i] = first[x];
            first[x] = i;
        }
        walk(s[0], s[0] + L, 0, 0, 0, 0);
        for (int i = 0; i < m; ++i)
            first[a[i].u] = -1;
    }
    void run() {
        divide(p.roots, int(p.arcs.size()));
        cout << "leaves " << leaves << ", visits " << visits << ", skipped " << hits << ", returns "
             << returns << ", t=" << elapsed() << endl;
    }
};
} // namespace simple
inline void simpleFaces(const Walks& w, int mode) {
    simple::Product p(w, mode);
    p.build();
    simple::Search(p).run();
}
} // namespace cover
