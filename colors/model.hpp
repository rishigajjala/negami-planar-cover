#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <cstddef>
#include <numeric>
#include <utility>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

// Number labels 0..5 in opposite pairs. Group elements take local labels
// to labels in a reference frame. product[g][h] acts by g after h.
namespace cover {
using std::array;
using std::cout;
using std::endl;
using std::max;
using std::min;
using std::pair;
using std::vector;
using Cost = std::int64_t;
using Small = std::uint16_t;
using Price = std::int32_t;
constexpr Cost infinity = Cost(1) << 58;

inline double elapsed() {
    using Clock = std::chrono::steady_clock;
    static auto start = Clock::now();
    return std::chrono::duration<double>(Clock::now() - start).count();
}
inline void check(bool valid, const char* what) {
    if (!valid)
        throw std::runtime_error(what);
}
template <class T> vector<T> read(std::istream& f, size_t n) {
    vector<T> result(n);
    f.read(reinterpret_cast<char*>(result.data()), n * sizeof(T));
    check(f.good(), "incomplete table");
    return result;
}
struct Group {
    using Perm = array<int, 6>;
    vector<Perm> p;
    int product[48][48], inverse[48], mask[48][64];
    Group() {
        Perm u{0, 1, 2, 3, 4, 5};
        do {
            bool ok = true;
            for (int i = 0; i < 6; ++i)
                ok &= (u[i ^ 1] == (u[i] ^ 1));
            if (ok)
                p.push_back(u);
        } while (std::next_permutation(u.begin(), u.end()));
        check(p.size() == 48, "permutation group");
        for (int g = 0; g < 48; ++g) {
            inverse[g] = -1;
            for (int h = 0; h < 48; ++h) {
                for (int x = 0; x < 6; ++x)
                    u[x] = p[g][p[h][x]];
                int z = std::find(p.begin(), p.end(), u) - p.begin();
                check(z < 48, "group product");
                product[g][h] = z;
                if (z == 0)
                    inverse[g] = h;
            }
            check(inverse[g] >= 0, "group inverse");
            for (int m = 0; m < 64; ++m) {
                int s = 0;
                for (int x = 0; x < 6; ++x)
                    if (m >> x & 1)
                        s |= 1 << p[g][x];
                mask[g][m] = s;
            }
        }
    }
};
struct Port {
    char type;
    int x, bit, n;
    array<int, 3> ray{};
    bool spare() const { return type == 'b' || type == 's'; }
    int neighbor() const {
        if (type == 'b')
            return ray[0];
        check(type == 's', "no spare ray");
        // The four peripheral neighbors have xor zero.
        return ray[0] ^ ray[1] ^ ray[2];
    }
    int pairset() const { return (1 << ray[0]) | (1 << ray[1]); }
    Port relabel(const Group::Perm& p) const {
        Port q = *this;
        q.x = p[x];
        for (int i = 0; i < n; ++i)
            q.ray[i] = p[ray[i]];
        return q;
    }
};
inline bool compatible(Port a, Port b) {
    if (a.spare() && b.spare())
        return a.neighbor() == b.x && b.neighbor() == a.x;
    if (a.x != b.x)
        return false;
    if (a.type == 'd' && b.type == 'd')
        return a.bit != b.bit && (a.pairset() | b.pairset()) == (63 ^ (3 << (a.x & ~1)));
    if ((a.type == 'l' && b.type == 't') || (a.type == 't' && b.type == 'l'))
        return a.ray[0] == b.ray[0] && a.ray[1] == b.ray[1];
    return false;
}
struct Message {
    int exit;                // from next port frame to current
    vector<int> word, marks; // word uses x+6 for a marked x
    int blank = 0;
};
struct Disk {
    int kind, degree, next;
    Port first;
    vector<Message> side;
    bool bank() const { return side.size() == 3; }
    const Message& message(int r) const { return side[bank() ? r % 3 : 0]; }
    void parse(std::istream& in) {
        Port& q = first;
        in >> kind >> degree >> next >> q.type >> q.x >> q.bit >> q.n;
        check(in.good() && q.n > 0 && q.n <= 3, "port length");
        for (int j = 0; j < q.n; ++j)
            in >> q.ray[j];
        int n;
        in >> n;
        check(in.good() && (n == 1 || n == 3), "number of phases");
        side.resize(n);
        for (Message& a : side) {
            int k;
            in >> a.exit >> k;
            check(in.good() && 0 <= a.exit && a.exit < 48 && 0 <= k && k <= 20, "message length");
            for (int j = 0; j < k; ++j) {
                int b;
                in >> b;
                check(in.good() && 0 <= b && b < 12, "message symbol");
                a.word.push_back(b);
                if (b < 6)
                    ++a.blank;
                else
                    a.marks.push_back(b - 6);
            }
        }
    }
};

struct Link {
    int i, j, g; // compatible ports, g takes j to i
    int reverse = -1;
    auto key() const { return std::tuple(i, j, g); }
};
struct Model {
    Group group;
    vector<Disk> disk;
    int types = 0, angles = 0;
    Cost D;
    vector<Link> link;
    void geometry(std::istream& file) {
        file >> types;
        check(file.good() && types == 1245, "root count");
        disk.resize(types);
        for (Disk& d : disk)
            d.parse(file);
        file >> std::ws;
        check(file.eof(), "unexpected disk records");
        vector<int> taken(types);
        for (auto& d : disk) {
            check(d.next >= 0 && d.next < types && !taken[d.next], "port rotation");
            taken[d.next] = 1;
            check(disk[d.next].kind == d.kind && disk[d.next].degree == d.degree, "disk type");
            check(!d.bank() || d.kind >= 8, "bank in short family");
        }
        for (int i = 0; i < types; ++i) {
            for (int j = 0; j < types; ++j) {
                for (int g = 0; g < 48; ++g) {
                    if (compatible(disk[i].first, disk[j].first.relabel(group.p[g])))
                        link.push_back({i, j, g});
                }
            }
        }
        for (Link& t : link) {
            auto k = std::tuple(t.j, t.i, group.inverse[t.g]);
            auto pos = std::lower_bound(link.begin(), link.end(), k,
                                        [](const Link& a, auto b) { return a.key() < b; });
            check(pos != link.end() && pos->key() == k, "absent reverse link");
            t.reverse = int(pos - link.begin());
        }
        check(link.size() == 841392, "transfer count");
    }
    Model(const char* path, Cost unit) : D(unit) {
        check(0 < D && D <= (1LL << 31), "unit");
        std::ifstream in(path);
        geometry(in);
    }
};
} // namespace cover
