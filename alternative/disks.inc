// Generate all the rooted lists from the incidences of the triangles.
using Perm = array<int, 6>;
vector<Perm> group;
int compose[ng][ng], inverse[ng], apply[ng][64];
int groupIndex(const Perm& p) {
    auto it = lower_bound(group.begin(), group.end(), p);
    CHECK(it != group.end() && *it == p);
    return int(it - group.begin());
}
void initializeGroup() {
    Perm p = {0, 1, 2, 3, 4, 5};
    do {
        if ((p[0] ^ 1) == p[1] && (p[2] ^ 1) == p[3] && (p[4] ^ 1) == p[5])
            group.push_back(p);
    } while (next_permutation(p.begin(), p.end()));
    CHECK(group.size() == ng);
    for (int g = 0; g < ng; g++) {
        for (int h = 0; h < ng; h++) {
            for (int a = 0; a < 6; a++)
                p[a] = group[g][group[h][a]];
            compose[g][h] = groupIndex(p);
            if (compose[g][h] == 0)
                inverse[g] = h;
        }
        for (int m = 0; m < 64; m++)
            for (int a = 0; a < 6; a++)
                if ((m >> a) & 1)
                    apply[g][m] |= 1 << group[g][a];
    }
}
struct Port {
    char kind;
    int site, bit;
    vector<int> ray;
    auto operator<=>(const Port&) const = default;
};
using Word = vector<pair<int, int>>;
using Disk = vector<pair<Port, Word>>;
using Family = vector<Disk>;
void relabel(Port& t, const Perm& p) {
    t.site = p[t.site];
    for (int& a : t.ray)
        a = p[a];
}
void relabel(Disk& d, const Perm& p) {
    for (auto& [t, w] : d) {
        relabel(t, p);
        for (auto& [a, m] : w)
            a = p[a];
    }
}
// Canonical labeling via lexicographic minimization by image, with early elimination.
int canonicalize(Disk& d) {
    array<int, ng> choices;
    iota(choices.begin(), choices.end(), 0);
    int n = ng;
    auto visit = [&](int x) {
        if (n == 1)
            return;
        int best = 6, keep = 0;
        for (int j = 0; j < n; j++) {
            int code = choices[j], y = group[code][x];
            if (y < best) {
                best = y;
                keep = 0;
            }
            if (y == best)
                choices[keep++] = code;
        }
        n = keep;
    };
    for (const auto& [t, w] : d) {
        visit(t.site);
        for (int y : t.ray)
            visit(y);
        for (auto [a, m] : w)
            visit(a);
    }
    CHECK(n == 1);
    int g = choices[0];
    relabel(d, group[g]);
    return inverse[g];
}
void rotateDisk(Disk& d) {
    rotate(d.begin(), d.begin() + 1, d.end());
}
map<pair<int, Disk>, Family> rawTypes;
void includeDisk(int kind, Family f) {
    const int n = int(f[0].size());
    CHECK(n == 3 || n == 4);
    for (int root = 0; root < n; root++) {
        for (auto& d : f) {
            CHECK(int(d.size()) == n);
            canonicalize(d);
            CHECK(d[0].first == f[0][0].first);
        }
        auto [it, inserted] = rawTypes.emplace(pair{kind, f[0]}, f);
        CHECK(inserted || it->second == f);
        for (auto& d : f)
            rotateDisk(d);
    }
}
void retainedDisks() {
    vector<int> rays{2, 3, 4, 5};
    do {
        // 'pairAt=4' encodes four singleton blocks.
        for (int pairAt : {0, 1, 2, 4}) {
            if (pairAt != 4 && rays[pairAt] / 2 == rays[pairAt + 1] / 2)
                continue;
            Disk d;
            for (int j = 0; j < 4;) {
                int width = (j == pairAt ? 2 : 1);
                Port t{width == 1 ? 'b' : 't', 0, 0,
                       vector<int>(rays.begin() + j, rays.begin() + j + width)};
                j += width;
                d.push_back({t, {{0, int(j == 4)}}});
            }
            includeDisk(0, {d});
        }
    } while (next_permutation(rays.begin(), rays.end()));
}
struct Patch {
    vector<int> labels;
    map<pair<int, int>, int> uses;
    void triangle(int a, int b, int c) {
        for (auto [u, v] : {pair{a, b}, pair{b, c}, pair{c, a}})
            ++uses[minmax(u, v)];
    }
    explicit Patch(int k) {
        if (k == -2) {
            labels = {4, 2, 5, 1, 4, 3, 5, 0};
            for (int j = 0; j < 8; j += 2)
                triangle(j, (j + 1) % 8, (j + 7) % 8);
            // The central square is filled as part of the same disk.
            for (int j = 1; j < 8; j += 2)
                ++uses[minmax(j, (j + 2) % 8)];
        } else if (k == -1) {
            labels = {0, 2, 4, 5, 1, 3};
            triangle(0, 1, 2);
            for (int j = 0; j < 3; j++)
                triangle(j, (j + 1) % 3, j + 3);
        } else {
            constexpr Perm word{0, 2, 4, 1, 3, 5};
            for (int j = 0; j < k + 2; j++)
                labels.push_back(word[j % 6]);
            for (int j = 0; j < k; j++)
                triangle(j, j + 1, j + 2);
        }
    }
    // The two directions and all decorations are generated independently.
    Disk read(int direction) const {
        int n = int(labels.size());
        vector<vector<int>> rim(n), neighbors(n);
        for (auto [uv, w] : uses) {
            auto [u, v] = uv;
            CHECK(w == 1 || w == 2);
            if (w == 1) {
                rim[u].push_back(v);
                rim[v].push_back(u);
            }
            neighbors[u].push_back(v);
            neighbors[v].push_back(u);
        }
        int first = -1;
        for (int j = 0; j < n; j++) {
            CHECK(rim[j].size() == 2);
            int s = 0;
            for (int a : neighbors[j])
                s |= 1 << labels[a];
            CHECK(size_t(popcount(unsigned(s))) == neighbors[j].size());
            CHECK(!(s & (3 << (labels[j] & ~1))));
            if (neighbors[j].size() < 4 && first == -1)
                first = j;
        }
        CHECK(first >= 0);
        Disk d;
        int prev = rim[first][direction], u = first;
        for (int j = 0; j < n; j++) {
            int next = rim[u][0] ^ rim[u][1] ^ prev;
            if (neighbors[u].size() == 4) {
                d.back().second.emplace_back(labels[u], 1);
            } else {
                vector<int> rays{labels[next]};
                for (int a : neighbors[u])
                    if (a != prev && a != next)
                        rays.push_back(labels[a]);
                rays.push_back(labels[prev]);
                CHECK(rays.size() == 2 || rays.size() == 3);
                d.push_back({Port{rays.size() == 2 ? 'l' : 's', labels[u], 0, rays}, {}});
            }
            prev = u;
            u = next;
            CHECK((j + 1 == n) == (u == first));
        }
        return d;
    }
};
void decorate(int k, Family f, int j = 0) {
    if (j == int(f[0].size())) {
        includeDisk(k, f);
        return;
    }
    bool tip = f[0][j].first.kind == 'l';
    for (int a = 0; a < (tip ? 3 : 2); a++) {
        for (auto& d : f) {
            auto& t = d[j].first;
            t.kind = tip ? (a == 2 ? 'l' : 'd') : 's';
            t.bit = a % 2;
        }
        decorate(k, f, j + 1);
    }
}
Word emit(const Disk& d) {
    auto [t, w] = d[0];
    const auto& q = d[1].first;
    if (t.kind == 's')
        w.insert(w.begin(), {t.site, t.bit ^ 1});
    if (q.kind == 's' || q.kind == 'd')
        w.emplace_back(q.site, q.bit);
    return w;
}
struct Action {
    int frame;
    int unmarked; // union of all emitted labels for the empty-face mode
    vector<int> marks;
    bool extension;
    auto operator<=>(const Action&) const = default;
};
vector<Action> acts;
map<Action, int> actIDs;
int getAction(const Action& a) {
    auto [it, ok] = actIDs.emplace(a, int(acts.size()));
    if (ok)
        acts.push_back(a);
    return it->second;
}
struct Type {
    int k, successor, degree;
    Port left, right;
    vector<int> action;
    bool variable() const { return action.size() > 1; }
};
vector<Type> types;
void makeCatalog() {
    retainedDisks();
    for (int k : {-2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9})
        for (int dir : {0, 1}) {
            Family f;
            // Extra variants 6..8 check the periodic continuation directly.
            for (int z = 0; z < (k >= 8 ? 9 : 1); z++)
                f.push_back(Patch(k + 2 * z).read(dir));
            decorate(k, f);
        }
    map<pair<int, Disk>, int> index;
    for (const auto& [key, f] : rawTypes)
        index.emplace(key, int(index.size()));
    for (const auto& [key, f] : rawTypes) {
        int k = key.first;
        const auto& d = f[0];
        Disk successor = d;
        rotateDisk(successor);
        canonicalize(successor);
        const auto& next = rawTypes.at({k, successor});
        Type t{k, index.at({k, successor}), int(d.size()), d[0].first, d[1].first, {}};
        bool bank = k >= 8 && !d[0].second.empty();
        vector<Action> alternatives;
        for (int z = 0; z < int(f.size()); z++) {
            auto r = f[z];
            rotateDisk(r);
            int g = canonicalize(r);
            CHECK(r == next[z]);
            Action a{g, 0, {}, bank && z >= 3};
            Word w = emit(f[z]);
            for (auto [label, marked] : w) {
                a.unmarked |= 1 << label;
                if (marked)
                    a.marks.push_back(label);
            }
            const auto& v = a.marks;
            for (int j = 2; j < int(v.size()); j++) {
                CHECK(((1 << (v[j] / 2)) | (1 << (v[j - 1] / 2)) | (1 << (v[j - 2] / 2))) == 7);
                if (j >= 3)
                    CHECK(v[j] == v[j - 3]);
            }
            if (!bank)
                CHECK(!z || a == alternatives[0]);
            if (t.left.kind == 'd' && t.right.kind == 'd' && v.empty())
                CHECK(w.size() == 1);
            if (bank) {
                CHECK(int(v.size()) >= 3 + z);
                if (z >= 3) {
                    const auto& shorter = alternatives[z - 3];
                    CHECK(g == shorter.frame);
                    auto longer = shorter.marks;
                    for (int j = 0; j < 3; j++)
                        longer.push_back(longer.at(longer.size() - 3));
                    CHECK(v == longer);
                }
            }
            alternatives.push_back(a);
            if (z == 0 || (bank && z < 6))
                t.action.push_back(getAction(a));
        }
        types.push_back(t);
    }
    for (int g = 0; g < ng; g++)
        getAction({g, -1, {}, false}); // link tagged -1
    CHECK(acts.size() < 32768);
    report(types.size(), " rooted disks, ", acts.size(),
           " distinct actions including link changes.");
    CHECK(types.size() == 1245);
    int banks = 0;
    for (int i = 0; i < int(types.size()); i++)
        for (int z = 0; z < (types[i].k >= 8 ? 6 : 1); z++) {
            int product = 0, j = i, n = 0;
            for (int a = 0; a < types[i].degree; a++) {
                const auto& t = types[j];
                n += t.variable();
                product = compose[product][acts[t.action[t.variable() ? z : 0]].frame];
                j = t.successor;
            }
            CHECK(product == 0 && j == i && n == (types[i].k >= 8 ? 2 : 0));
            banks += types[i].variable() && !z;
        }
    report("Variable rooted corners ", banks);
    rawTypes.clear();
}
