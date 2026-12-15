// Compile with C++20. This is a differential test for Product and Search,
// not a verifier for the paper. No changes to the source under test.
#include "../colors/faces.hpp"
#include <random>
#include <cassert>
#include <set>
#include <cstdlib>

using namespace cover;
using namespace cover::simple;
using std::string;
constexpr Cost D = 1610612736, C = 2 * D, floor_angle = (C + 35) / 36;
std::mt19937 rng(181631);
int rnd(int n) {
    return int(rng() % unsigned(n));
}

struct Corner {
    int change = 0, link = 0;
    bool rim = false, bare = false, periodic = false;
    vector<int> letters, marks;
    Cost price = 0, fee = 0;
};

struct Witness {
    int mode;
    vector<Corner> circle;
};
struct Sink : std::streambuf {
    int overflow(int c) override { return c; }
};
Sink sink;

// Describe the same cycle using W. Give each corner and link a private
// intermediate vertex so the prescribed walk is the only simple cycle.
// For periodic corners, decoy phases have the largest possible price.
void install(Walks& w, const vector<Corner>& circle) {
    int n = int(circle.size());
    auto& m = w.m;
    w.edges.clear();
    w.prices.clear();
    w.type.clear();
    m.link.clear();
    m.disk.clear();
    m.types = 2 * n;
    m.angles = n;
    w.pre = 2 * n;
    w.vertices = 2 * w.pre;
    for (int i = 0; i < n; ++i) {
        const auto& a = circle[i];
        Disk m0{};
        m0.first.type = a.rim ? 'd' : 'b';
        m0.next = n + i;
        m0.kind = a.periodic ? 8 : 1;
        assert(!(a.bare && a.rim));
        vector<int> base = a.marks;
        if (a.periodic)
            base.resize(base.size() - 3);
        vector<int> word = a.letters;
        for (int x : base)
            word.push_back(x + 6);
        m0.side.assign(a.periodic ? 3 : 1, Message{a.change, word, base, int(a.letters.size())});
        // Insert m1 at its desired index in the final vector after m0.
        m.disk.push_back(std::move(m0));
        m.link.push_back({n + i, (i + 1) % n, a.link, -1});
        w.type.push_back(i);
        w.edges.push_back({i, w.pre + n + i, int(w.prices.size()), a.price});
        if (a.periodic) {
            int z = 3 + rnd(3);
            for (int k = 0; k < 6; k++)
                w.prices.push_back(k == z ? Price(a.price) : 2147483647);
        } else
            w.prices.push_back(Price(a.price));
    }
    for (int i = 0; i < n; ++i) {
        Disk m1{};
        m1.first.type = circle[i].bare ? 'b' : 'd';
        m1.next = i;
        m1.side.push_back({0, {0}, {}, 1});
        m.disk.push_back(m1);
        w.type.push_back(n + i);
        w.edges.push_back({w.pre + n + i, (i + 1) % n, -1 - i, circle[i].fee});
    }
}

// Independently concatenate the physical labels, without any subset
// automaton. The entire putative walk is an argument.
bool oracle(const Group& group, const Witness& w) {
    const auto& c = w.circle;
    Cost sum = 0;
    Group::Perm p = group.p[0];
    vector<int> marks, word;
    vector<std::set<int>> periods;
    bool bare = false, allrim = true;
    for (auto& a : c) {
        assert(a.price >= floor_angle && a.price <= 2147483647 && a.fee >= 0 &&
               a.fee <= 2147483647);
        sum += a.price + a.fee;
        bare |= a.bare;
        allrim &= a.rim;
        for (int x : a.letters)
            word.push_back(p[x]);
        for (int x : a.marks)
            marks.push_back(p[x]);
        if (a.periodic)
            periods.emplace_back(marks.end() - 3, marks.end());
        for (int g : {a.change, a.link}) {
            auto q = p;
            for (int x = 0; x < 6; ++x)
                p[x] = q[group.p[g][x]];
        }
    }
    if (sum >= C || p != group.p[0])
        return false;
    if (w.mode == 0) {
        if (!marks.empty() || (!bare && !allrim))
            return false;
        if (bare)
            return std::set<int>(word.begin(), word.end()).size() >= 4;
        // Deleting a final rim corner leaves >=4 distinct labels.
        for (int x : word) {
            (void)x;
            if (std::set<int>(word.begin() + 1, word.end()).size() >= 4)
                return true;
            std::rotate(word.begin(), word.begin() + 1, word.end());
        }
        return false;
    }
    if (w.mode == 1)
        return marks.size() == 6 && std::set<int>(marks.begin(), marks.end()).size() == 6;
    int n = int(marks.size());
    if (n < 12)
        return false;
    for (int x = 0; x < 6; ++x)
        for (int y = 0; y < x; ++y) {
            bool hits = true;
            for (auto& t : periods)
                if (!t.count(x) && !t.count(y))
                    hits = false;
            int both = std::count(marks.begin(), marks.end(), x) +
                       std::count(marks.begin(), marks.end(), y);
            if (hits && 3 * both > n)
                return false;
        }
    // Look for disjoint circular intervals of length six by start index.
    vector<int> starts;
    for (int i = 0; i < n; ++i) {
        std::set<int> items;
        for (int j = 0; j < 6; ++j)
            items.insert(marks[(i + j) % n]);
        if (items.size() == 6)
            starts.push_back(i);
    }
    for (int a : starts)
        for (int b : starts)
            if (b - a >= 6 && n - b + a >= 6)
                return true;
    return false;
}

long long tests[3][2]{};
void run_check(Walks& w, const Witness& t, bool wanted) {
    bool caught = false;
    auto prior = cout.rdbuf(&sink);
    try {
        simpleFaces(w, t.mode);
    } catch (const std::exception& e) {
        if (string(e.what()) != (t.mode == 2 ? "underpaid closed walk passes all pair tests"
                                             : "underpaid return with zero or one apex"))
            throw;
        caught = true;
    }
    cout.rdbuf(prior);
    if (caught != wanted) {
        std::cerr << "mismatch mode=" << t.mode << " expected=" << wanted << " caught=" << caught
                  << "\n";
        for (auto a : t.circle) {
            std::cerr << a.price << '+' << a.fee << " change " << a.change << ' ' << a.link << ' ';
            for (auto x : a.marks)
                std::cerr << x;
            std::cerr << "\n";
        }
        std::abort();
    }
    ++tests[t.mode][caught];
}

void probe(Walks& w, const Witness& t, int expect = -1, bool duplicates = false) {
    bool wanted = oracle(w.m.group, t);
    if (expect >= 0)
        assert(wanted == bool(expect));
    install(w, t.circle);
    // Parallel arcs with identical action but different cost exercise
    // dominance on both orders and create routes just over the threshold.
    if (duplicates) {
        auto extra = w.edges;
        int n = int(t.circle.size());
        for (auto it = extra.begin() + n; it != extra.end(); ++it)
            it->lower += 1;
        if (rnd(2))
            w.edges.insert(w.edges.end(), extra.begin(), extra.end());
        else
            w.edges.insert(w.edges.begin(), extra.begin(), extra.end());
    }
    run_check(w, t, wanted);
}

// Each circle word is now a sequence of independent petal excursions:
// hub -> petal -> hub. Enumerate every affordable sequence of petals
// directly, then ask the optimized solver on the merged W graph.
void petal_probe(Walks& w, int mode, int k) {
    auto& group = w.m.group;
    Witness t{mode, vector<Corner>(5)};
    auto& hub = t.circle[0];
    hub.price = floor_angle;
    hub.bare = true;
    int flips = 0;
    for (int g = 0; g < 48; ++g)
        if (group.p[g] == Group::Perm{1, 0, 3, 2, 5, 4})
            flips = g;
    assert(flips);
    for (int j = 1; j <= 4; ++j) {
        auto& a = t.circle[j];
        a.price = (mode == 2 ? C / 4 : C / 2) - floor_angle;
        if (j == 1 && k % 2)
            a.price -= 1;
        if (k % 4 == 2)
            a.price -= C / 14;
        a.bare = true;
        if (!mode)
            a.letters = j % 2 ? vector<int>{0, 2} : vector<int>{1, 3};
        else
            a.marks = j % 2 ? vector<int>{0, 2, 4} : vector<int>{1, 3, 5};
        a.change = rnd(48);
        int effect = 0;
        if (j >= 3)
            effect = rnd(48);
        if (k % 5 == 1)
            effect = flips;
        else if (k % 5 == 2)
            effect = rnd(48);
        a.link = group.product[group.inverse[a.change]][effect];
    }
    Witness path{mode, {}};
    bool wanted = false;
    auto enumerate = [&](auto&& recurse, Cost total) -> void {
        if (total >= C)
            return;
        if (total > 0 && oracle(group, path))
            wanted = true;
        for (int j = 1; j <= 4; ++j) {
            path.circle.push_back(hub);
            path.circle.push_back(t.circle[j]);
            recurse(recurse, total + hub.price + t.circle[j].price);
            path.circle.pop_back();
            path.circle.pop_back();
        }
    };
    enumerate(enumerate, 0);
    install(w, t.circle);
    for (int i = 1; i <= 4; ++i) {
        // Existing step 0 -> 1 remains. Redirect every petal to the
        // common hub and add the other three hub exits.
        w.m.link[i].j = 0;
        w.edges[5 + i].v = 0;
        if (i > 1) {
            auto edge = w.edges[5];
            edge.v = i;
            edge.number = -1 - int(w.m.link.size());
            auto record = w.m.link[0];
            record.j = i;
            w.m.link.push_back(record);
            w.edges.push_back(edge);
        }
    }
    std::shuffle(w.edges.begin(), w.edges.end(), rng);
    run_check(w, t, wanted);
}

// Compare every oriented rooted triple with the actual materialized
// compatibility list. Use set operations, never the spare-ray XOR identity.
void link_check(const Model& m) {
    int n = int(m.disk.size()), p = 0;
    auto candidates = [&](const Port& a, const Port& b, const Group::Perm& g) {
        int x = a.x, y = g[b.x];
        if ((a.type == 's' || a.type == 'b') && (b.type == 's' || b.type == 'b')) {
            auto wants = [](const Port& port, int v) {
                if (port.type == 'b')
                    return port.ray[0] == v;
                return port.x / 2 != v / 2 &&
                       std::find(port.ray.begin(), port.ray.end(), v) == port.ray.end();
            };
            int z = int(std::find(g.begin(), g.end(), x) - g.begin());
            return wants(a, y) && wants(b, z);
        }
        if (x != y)
            return false;
        if (a.type == 'd' && b.type == 'd' && a.bit + b.bit == 1) {
            std::set<int> rays = {a.ray[0], a.ray[1], g[b.ray[0]], g[b.ray[1]]};
            return rays.size() == 4 && !rays.count(x) && !rays.count(x ^ 1);
        }
        if ((a.type == 'l' && b.type == 't') || (a.type == 't' && b.type == 'l'))
            return a.ray[0] == g[b.ray[0]] && a.ray[1] == g[b.ray[1]];
        return false;
    };
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            for (int g = 0; g < 48; ++g) {
                if (!candidates(m.disk[i].first, m.disk[j].first, m.group.p[g]))
                    continue;
                const auto &a = m.link.at(p), b = m.link.at(a.reverse);
                assert(a.i == i && a.j == j && a.g == g);
                assert(b.i == j && b.j == i && b.reverse == p);
                for (int x = 0; x < 6; ++x)
                    assert(m.group.p[g][m.group.p[b.g][x]] == x);
                ++p;
            }
    assert(p == int(m.link.size()));
    cout << "All " << n * n * 48 << " potential triples tested, " << p << " accepted\n";
}

struct Hop {
    int x, y, edge;
};
Witness extract(Walks& w, int mode, vector<Hop> hops) {
    Witness t{mode, {}};
    for (int j = 0; j < int(hops.size()); ++j) {
        auto [x, y, e] = hops[j];
        int next = hops[(j + 1) % hops.size()].x;
        const auto& d = w.m.disk[w.type[x]];
        const auto& f = w.m.disk[w.type[y]];
        assert(d.next == w.type[y] && !d.bank());
        Corner a;
        a.bare = f.first.spare();
        a.rim = d.first.type == 'd' && f.first.type == 'd';
        a.marks = d.message(0).marks;
        for (int z : d.message(0).word)
            if (z < 6)
                a.letters.push_back(z);
        int found = 0;
        for (auto& arc : w.edges) {
            if (arc.u == x && arc.v == w.pre + y) {
                a.price = w.charge(arc, 0);
                a.change = w.frame(arc, 0);
                ++found;
            }
            if (arc.u == w.pre + y && arc.v == next && arc.number == -1 - e) {
                a.fee = w.charge(arc, 0);
                a.link = w.frame(arc, 0);
                ++found;
            }
        }
        assert(found == 2);
        t.circle.push_back(a);
    }
    return t;
}

void random_frame(const Group& group, Witness& t) {
    int g = 0;
    for (auto& a : t.circle) {
        for (auto& x : a.letters)
            x = group.p[group.inverse[g]][x];
        for (auto& x : a.marks)
            x = group.p[group.inverse[g]][x];
        a.change = rnd(48);
        g = group.product[g][a.change];
        a.link = (&a == &t.circle.back()) ? group.inverse[g] : rnd(48);
        g = group.product[g][a.link];
    }
    assert(!g);
}

void weigh(Witness& t, Cost sum) {
    int n = int(t.circle.size());
    Cost rem = sum - floor_angle * n;
    assert(rem >= 0);
    for (auto& a : t.circle) {
        a.price = floor_angle;
        a.fee = 0;
    }
    while (rem) {
        auto& a = t.circle[rnd(n)];
        Cost& p = rnd(2) ? a.price : a.fee;
        Cost x = std::min({rem, Cost(2147483647) - p, Cost(1 + rnd(820000000))});
        rem -= x;
        p += x;
    }
}

int main() {
    std::ifstream data("charges", std::ios::binary);
    auto header = read<Price>(data, 2);
    assert(header[1] == D);
    Model m("catalog.txt", D);
    Walks w(m, data);
    link_check(m);
    vector<Witness> examples;
    examples.push_back(extract(w, 0,
                               {{7622, 6843, 61560},
                                {7622, 6931, 61561},
                                {7675, 6933, 61561},
                                {7674, 6843, 61560},
                                {7622, 6843, 61560}}));
    examples.push_back(extract(
        w, 0,
        {{2650, 3243, 39405}, {3709, 4811, 51793}, {2735, 3247, 39396}, {3247, 2844, 34872}}));
    examples.push_back(extract(w, 1,
                               {{58, 43, 6},
                                {714, 300, 4578},
                                {7980, 7834, 65619},
                                {7272, 8086, 66516},
                                {7154, 7671, 65169},
                                {7282, 8008, 66438}}));
    examples.push_back(
        extract(w, 1, {{285, 643, 12156}, {153, 285, 4058}, {741, 417, 5870}, {880, 741, 13968}}));
    examples.push_back(extract(w, 1,
                               {{15667, 14371, 234807},
                                {24649, 30317, 731966},
                                {15524, 13878, 224647},
                                {12197, 12951, 164160}}));
    examples.push_back(extract(w, 2,
                               {{23368, 22854, 562962},
                                {23397, 22827, 562990},
                                {23564, 23345, 614082},
                                {5355, 4132, 47322},
                                {5232, 4280, 48028},
                                {23058, 22919, 573114}}));
    for (int k = 0; k < int(examples.size()); ++k) {
        auto t = examples[k];
        probe(w, t, 0);
        if (!k)
            continue; // Underpaid but nonidentity product.
        for (auto& a : t.circle) {
            --a.price;
            probe(w, t, 1, true);
            ++a.price;
        }
    }
    cout << "Extracted five tight examples and one nonidentity example. Every one-unit corner "
            "perturbation detected.\n";
    for (int k = 0; k < 260; ++k) {
        Witness t{k % 3, {}};
        int n = 5 + rnd(31);
        if (t.mode == 0) {
            bool rim = rnd(2);
            for (int j = 0; j < n; ++j) {
                Corner a;
                a.rim = rim;
                a.bare = !rim && rnd(3) == 0;
                a.letters = {j < 4 ? j : rnd(6)};
                t.circle.push_back(a);
            }
            if (!rim)
                t.circle[rnd(n)].bare = true;
        } else if (t.mode == 1) {
            vector<int> q{0, 1, 2, 3, 4, 5};
            std::shuffle(q.begin(), q.end(), rng);
            t.circle.resize(n);
            for (int i = 0; i < 6; ++i)
                t.circle[i % n].marks.push_back(q[i]);
            std::shuffle(t.circle.begin(), t.circle.end(), rng);
        } else {
            int groups = rnd(4) + 2;
            vector<int> marks;
            for (int i = 0; i < groups; ++i) {
                vector<int> q{0, 1, 2, 3, 4, 5};
                std::shuffle(q.begin(), q.end(), rng);
                marks.insert(marks.begin() + rnd(int(marks.size() + 1)), q.begin(), q.end());
            }
            while (!marks.empty()) {
                int m0 = min(int(marks.size()), 1 + rnd(3));
                Corner a;
                a.marks.assign(marks.begin(), marks.begin() + m0);
                marks.erase(marks.begin(), marks.begin() + m0);
                t.circle.push_back(a);
            }
            while (int(t.circle.size()) < n)
                t.circle.insert(t.circle.begin() + rnd(int(t.circle.size())), Corner{});
        }
        weigh(t, C - 1);
        random_frame(m.group, t);
        probe(w, t, 1, true);
        if (k % 2)
            t.circle[0].change = (t.circle[0].change + 1) % 48;
        else
            weigh(t, C);
        probe(w, t, 0, true);
    }
    // Both useful group boundaries occur strictly inside corners.
    // Some circles need a further period to make the totals equal.
    for (int k = 0; k < 120; ++k) {
        Witness t{2, {}};
        t.circle.resize(2 + rnd(8));
        for (int i = 0; i < 2; ++i) {
            auto& a = t.circle[i];
            a.periodic = true;
            int n = 2 + rnd(2);
            for (int j = 0; j < n; ++j)
                for (int x : {0, 2, 4})
                    a.marks.push_back(x + i);
        }
        // Selected phases use fixed lists of length 6 or 9. Force all
        // the other phase choices over C by keeping the rest costly.
        for (auto& a : t.circle)
            a.price = floor_angle;
        auto extra = floor_angle * Cost(t.circle.size() - 2);
        t.circle[0].price = C / 2 - (k % 3);
        t.circle[1].price = C / 2 - 1 + (k % 3) - extra;
        if (t.circle.size() >= 8 && t.circle[1].price <= C - 2147483647) {
            Cost delta = 1 + (C - 2147483647) - t.circle[1].price;
            t.circle[1].price += delta;
            t.circle[0].price -= delta;
        }
        random_frame(m.group, t);
        probe(w, t, 1, true);
        t.circle[(k / 3) % 2].fee = 1;
        probe(w, t, 0, true);
    }
    // Adversarial unbalanced words that already have two intervals.
    // The failed pair must be detected after a nonidentity relabeling.
    for (int k = 0; k < 60; ++k) {
        Witness t{2, {}};
        t.circle.resize(6);
        for (int i = 0; i < 5; ++i)
            t.circle[i].marks = {i % 2, 2 + i % 2, 4 + i % 2};
        // Keep each corner a legitimate distinct-label string.
        t.circle[5].marks = {0, 2};
        random_frame(m.group, t);
        weigh(t, C - 1);
        probe(w, t, 0, true);
    }
    for (int mode = 0; mode < 3; ++mode)
        for (int k = 0; k < 40; ++k)
            petal_probe(w, mode, k);
    // All Boolean predicates on prefixes through length 16. Each array
    // element identifies its original position. Leave a sentinel suffix.
    {
        Product p(w, 2);
        Search r(p);
        int cases = 0;
        for (int n = 0; n <= 16; ++n)
            for (unsigned mask = 0; mask < (1u << n); ++mask) {
                p.arcs.resize(n + 6);
                for (int i = 0; i < n + 6; ++i)
                    p.arcs[i].u = i;
                int k = r.retain(n, [&](const auto& a) { return (mask >> a.u) & 1; });
                assert(k == std::popcount(mask));
                unsigned seen = 0;
                for (int i = 0; i < n; ++i) {
                    int old = p.arcs[i].u;
                    assert(0 <= old && old < n);
                    seen |= 1u << old;
                    assert(((mask >> old) & 1) == unsigned(i < k));
                }
                assert(std::popcount(seen) == n);
                for (int i = n; i < n + 6; ++i)
                    assert(p.arcs[i].u == i);
                ++cases;
            }
        cout << "retain predicates " << cases << "\n";
    }
    for (int i = 0; i < 3; ++i)
        cout << "Mode " << i << ": " << tests[i][1] << " witnesses caught, " << tests[i][0]
             << " controls rejected\n";
}
