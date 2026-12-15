// Check the frozen color verifier against a direct prefix and suffix test.
#include "../colors/faces.hpp"
using namespace cover;
using namespace cover::simple;
struct Tests {
    Group g;
    long scans = 0, updates = 0, phases = 0;
    void test(const Message& a, int z, bool bare, bool rim) {
        ++phases;
        for (int mode = 0; mode < 3; ++mode) {
            Rule r(g, mode, a.exit, a.marks, z >= 3, a.word, bare, rim);
            if (z && mode < 2)
                check(!r.normal.source && !r.close.source, "nonzero phase without repeats");
            vector<int> s = a.marks;
            if (z >= 3)
                s.insert(s.end(), a.marks.end() - 3, a.marks.end());
            check(r.priority == (mode == 1 ? int(s.size()) : mode == 0 && bare), "wrong priority");
            for (int p = 0; p < 48; ++p) {
                ++updates;
                auto t = r.step[p];
                int c[6]{}, hit[6]{};
                for (int x : s)
                    ++c[g.p[p][x]];
                if (z >= 3)
                    for (int x : a.marks)
                        hit[g.p[p][x]] = 1;
                int index = 0;
                for (int x = 0; x < 6; ++x) {
                    check(g.p[t.frame][x] == g.p[p][g.p[a.exit][x]], "wrong frame");
                    check(int((t.count >> (10 * x)) & 1023) == c[x], "wrong count");
                    for (int y = 0; y < x; ++y) {
                        bool miss = z >= 3 && !hit[x] && !hit[y];
                        check(miss == bool(t.missed >> index & 1), "missed pair");
                        ++index;
                    }
                }
            }
            if (z >= 3)
                for (int i = 0; i < 4; ++i)
                    s.insert(s.end(), a.marks.end() - 3, a.marks.end());
            int length = int(s.size()), k = min(3, length);
            int pre[4] = {}, suf[4] = {};
            for (int j = 1; j <= k; ++j) {
                pre[j] = pre[j - 1] | (1 << s[j - 1]);
                suf[j] = suf[j - 1] | (1 << s[length - j]);
                check(int(std::popcount(unsigned(pre[j]))) == j, "repeated prefix");
                check(int(std::popcount(unsigned(suf[j]))) == j, "repeated suffix");
            }
            Bits trans[64]{};
            for (int x = 0; x < 64; ++x) {
                ++scans;
                Bits expected[2]{};
                auto add = [&](int u, int closed) {
                    int y = 0;
                    for (int h = 0; h < 6; ++h)
                        if (u >> g.p[a.exit][h] & 1)
                            y |= 1 << h;
                    expected[closed] |= Bits(1) << y;
                    if (!closed)
                        trans[y] |= Bits(1) << x;
                };
                if (!mode && !length) {
                    int y = x;
                    for (int v : a.word)
                        y |= 1 << v;
                    add(std::popcount(unsigned(y)) >= 4 ? 63 : y, 0);
                    if (x == 63 && (bare || rim))
                        add(0, 1);
                }
                if (mode == 1 && x != 63 && length <= 3 && !(x & pre[k])) {
                    int y = x | pre[k];
                    add(y == 63 ? 0 : y, y == 63);
                }
                if (mode == 2 && x != 63) {
                    if (!x)
                        for (int h = 0; h <= k; ++h)
                            add(suf[h], 0);
                    if (x && length <= 3 && !(x & pre[k]) && (x | pre[k]) != 63)
                        add(x | pre[k], 0);
                    for (int j = 1; j <= k; ++j)
                        if (x == (63 ^ pre[j]))
                            for (int h = 0; h <= k && h + j <= length; ++h)
                                add(suf[h], 1);
                }
                check(r.normal.row[x] == expected[0] && r.close.row[x] == expected[1],
                      "scan mismatch");
            }
            for (int i = 0; i < 64; ++i)
                check(r.reverse.row[i] == trans[i], "transpose");
        }
    }
};
int main(int argc, char** argv) {
    check(argc == 2, "provide catalog");
    Model m(argv[1], 1610612736);
    Tests t;
    for (auto& d : m.disk)
        for (int z = 0; z < (d.bank() ? 6 : 1); ++z)
            t.test(d.message(z), z, false, d.first.type == 'd' && m.disk[d.next].first.type == 'd');
    for (int g = 0; g < 48; ++g)
        for (bool bare : {false, true})
            t.test({g, {}, {}}, 0, bare, false);
    vector<Search::Record> cache(1u << 19);
    for (auto& x : cache)
        check(x.goal == -1 && x.u == -1 && x.flags == 0 && x.count == 0 && x.paid == 0,
              "cache sentinel");
    for (int x = 0; x < 6; ++x)
        check(t.g.p[0][x] == x, "identity");
    cout << "actions " << t.phases << " rows " << t.scans << " updates " << t.updates
         << " empty cache records " << cache.size() << endl;
}
