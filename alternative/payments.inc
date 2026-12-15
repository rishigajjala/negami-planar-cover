// Directed links in the order of the catalog.
struct Link {
    int i, j, g;
    int reverse = -1, block = -1;
    auto key() const { return tuple{i, j, g}; }
};
vector<Link> links;

int bare(const Port& p) {
    if (p.kind == 'b')
        return p.ray[0];
    if (p.kind != 's')
        return -1;
    // XOR all six labels then remove this axis and the three known neighbors.
    int x = 1 ^ p.site ^ (p.site ^ 1);
    for (int a : p.ray)
        x ^= a;
    return x;
}
bool compatible(const Port& p, const Port& q) {
    if (p.kind == 's' || p.kind == 'b')
        return bare(p) == q.site && bare(q) == p.site;
    if (p.site != q.site)
        return false;
    if (p.kind == 't' || p.kind == 'l')
        return (p.kind == 't' ? q.kind == 'l' : q.kind == 't') && p.ray == q.ray;
    if (p.kind != 'd' || q.kind != 'd' || p.bit == q.bit)
        return false;
    int m = 3 << (p.site & ~1);
    for (int a : p.ray)
        m |= 1 << a;
    for (int a : q.ray)
        m |= 1 << a;
    return m == all;
}
void getLinks() {
    map<Port, int> pset;
    vector<int> ids;
    for (const auto& t : types) {
        auto [it, ok] = pset.emplace(t.left, int(pset.size()));
        ids.push_back(it->second);
    }
    int np = int(pset.size());
    vector<vector<int>> changes(np * np);
    for (const auto& [p, id] : pset)
        for (const auto& [q, jd] : pset)
            for (int g = 0; g < ng; g++) {
                Port r = q;
                relabel(r, group[g]);
                if (compatible(p, r))
                    changes[id * np + jd].push_back(g);
            }
    for (int i = 0; i < int(ids.size()); i++)
        for (int j = 0; j < int(ids.size()); j++)
            for (int g : changes[ids[i] * np + ids[j]])
                links.push_back({i, j, g});
    for (auto& l : links) {
        auto k = tuple{l.j, l.i, inverse[l.g]};
        auto it = lower_bound(links.begin(), links.end(), k,
                              [](const Link& t, auto key) { return t.key() < key; });
        CHECK(it != links.end() && it->key() == k);
        l.reverse = int(it - links.begin());
    }
    report(links.size(), " compatible directed links over ", np, " first ports.");
    CHECK(links.size() == 841392);
}

struct Edge {
    int source, target;
    u32 cost;
    int code;
};
vector<Edge> walkArcs;
vector<int> vertexType;
int splitClass; // Pre-color x has vertex x, post-color x has vertex x+splitClass.

struct Reader {
    vector<u8> bytes;
    size_t pos = 0;
    explicit Reader(const char* path) : bytes(19725688) {
        ifstream in(path, ios::binary);
        CHECK(in.read(reinterpret_cast<char*>(bytes.data()), streamsize(bytes.size())));
        CHECK(in.peek() == char_traits<char>::eof() && !in.bad());
    }
    int small() {
        CHECK(pos + 2 <= bytes.size());
        pos += 2;
        return bytes[pos - 2] + 256 * bytes[pos - 1];
    }
    // The header and all 32-bit data must be nonnegative signed integers.
    int number() {
        int lo = small(), hi = small();
        CHECK(hi < 32768);
        return lo + 65536 * hi;
    }
};
struct Block {
    int first, size;
};
// Angle[u,v] stores the selector's global color x and the index of the
// first payment, with the second color and then the bank choice varying.
struct Angle {
    int x, first;
};
struct Payments {
    vector<int> base; // blocks of type i are [base[i],base[i+1])
    vector<Block> blocks;
    vector<vector<Angle>> angles; // row u, indexed locally in the next type
    vector<int> allowance, alpha;
    vector<int> linkStart, lambda;
    explicit Payments(const char* path) {
        Reader r(path);
        CHECK(r.number() == 0x434f4c31 && r.number() == D);
        base.push_back(0);
        for (size_t i = 0; i < types.size(); i++) {
            int width = r.small();
            CHECK(width > 0);
            base.push_back(base.back() + width);
        }
        CHECK(base.back() == 25069);
        for (int j = 0; j < int(links.size()); j++) {
            auto& l = links[j];
            l.block = base[l.i] + r.small();
            CHECK(l.block < base[l.i + 1] && links[l.reverse].reverse == j);
        }
        vertexType.reserve(2 * 35230);
        for (int i = 0; i < int(types.size()); i++)
            for (int u = base[i]; u < base[i + 1]; u++) {
                int width = r.small();
                CHECK(width > 0 && width <= 35230 - int(vertexType.size()));
                blocks.push_back({int(vertexType.size()), width});
                vertexType.insert(vertexType.end(), width, i);
            }
        CHECK(vertexType.size() == 35230);
        splitClass = int(vertexType.size());
        for (int x = 0; x < splitClass; x++)
            vertexType.push_back(vertexType[x]);
        angles.resize(blocks.size());
        int n = 0;
        i64 selectors = 0;
        for (int i = 0; i < int(types.size()); i++) {
            int j = types[i].successor, nz = int(types[i].action.size());
            for (int u = base[i]; u < base[i + 1]; u++)
                for (int v = base[j]; v < base[j + 1]; v++) {
                    int x = r.small();
                    CHECK(x < blocks[u].size);
                    angles[u].push_back({blocks[u].first + x, n});
                    ++selectors;
                    n += nz * blocks[v].size;
                    CHECK(n <= int(r.bytes.size() / 4));
                }
        }
        for (int x = 0; x < splitClass; x++)
            allowance.push_back(r.number());
        for (int k = 0; k < n; k++) {
            int price = r.number();
            CHECK(36 * i64(price) >= C);
            alpha.push_back(price);
        }
        for (const auto& l : links) {
            linkStart.push_back(int(lambda.size()));
            int s = blocks[l.block].size, t = blocks[links[l.reverse].block].size;
            for (int x = 0; x < s; x++)
                for (int y = 0; y < t; y++)
                    lambda.push_back(r.number());
        }
        CHECK(r.pos == r.bytes.size());
        report(blocks.size(), " blocks, ", splitClass, " colors, ", selectors, " selectors.");
        report(alpha.size(), " corner weights, ", lambda.size(), " link payments.");
    }
    // One arc per payment. On a reversed link the local indices are swapped.
    void buildGraph() const {
        walkArcs.reserve(alpha.size() + lambda.size());
        i64 excess = numeric_limits<i64>::min(), tight = 0;
        for (int j = 0; j < int(links.size()); j++) {
            auto l = links[j];
            auto a = blocks[l.block], b = blocks[links[l.reverse].block];
            int code = actIDs.at({l.g, -1, {}, false});
            for (int x = 0; x < a.size; x++)
                for (int y = 0; y < b.size; y++) {
                    int s = a.first + x, t = b.first + y;
                    int left = lambda[linkStart[j] + x * b.size + y];
                    int right = lambda[linkStart[l.reverse] + y * a.size + x];
                    i64 delta = i64(left) + right - allowance[s] - allowance[t];
                    if (delta > 0)
                        throw runtime_error("Excess payment at link " + to_string(j) +
                                            " with colors " + to_string(s) + " and " +
                                            to_string(t));
                    excess = max(excess, delta);
                    tight += delta == 0;
                    walkArcs.push_back({s + splitClass, t, u32(left), code});
                }
        }
        report("Maximum link excess ", excess, ", ", tight, " tight directed color pairs.");
        for (int i = 0; i < int(types.size()); i++) {
            const auto& codes = types[i].action;
            int j = types[i].successor;
            for (int u = base[i]; u < base[i + 1]; u++)
                for (int v = base[j]; v < base[j + 1]; v++) {
                    auto a = angles[u][v - base[j]];
                    int p = a.first;
                    for (int y = 0; y < blocks[v].size; y++)
                        for (int code : codes) {
                            int t = blocks[v].first + y;
                            walkArcs.push_back({a.x, t + splitClass, u32(alpha[p++]), code});
                        }
                }
        }
        CHECK(walkArcs.size() == alpha.size() + lambda.size());
        report(vertexType.size(), " vertices, ", walkArcs.size(),
               " arcs in the alternating graph.");
    }
    // Enumerate the full Cartesian product of blocks. Equal rooted types
    // at different positions still use independent loop indices.
    void nodes() const {
        vector<bool> seen(types.size());
        int orbits = 0;
        i64 counts[5] = {}, tight[5] = {}, excess[5] = {0, 0, 0, -2 * D, -2 * D};
        for (int i = 0; i < int(types.size()); i++)
            if (!seen[i]) {
                ++orbits;
                int d = types[i].degree, j = i;
                int lo[4], hi[4], nz[4], u[4];
                i64 expected = types[i].k >= 8 ? 6 : 1;
                for (int k = 0; k < d; k++) {
                    seen[j] = true;
                    lo[k] = base[j];
                    hi[k] = base[j + 1];
                    nz[k] = int(types[j].action.size());
                    expected *= hi[k] - lo[k];
                    j = types[j].successor;
                }
                CHECK(j == i);
                i64 before = counts[d];
                auto enumerate = [&](auto&& self, int k) -> void {
                    if (k < d) {
                        for (u[k] = lo[k]; u[k] < hi[k]; u[k]++)
                            self(self, k + 1);
                        return;
                    }
                    Angle a[4];
                    for (int h = 0; h < d; h++) {
                        int r = (h + 1) % d;
                        a[h] = angles[u[h]][u[r] - lo[r]];
                    }
                    for (int z = 0; z < (types[i].k >= 8 ? 6 : 1); z++) {
                        i64 cost = 0;
                        for (int h = 0; h < d; h++) {
                            int r = (h + 1) % d, y = a[r].x;
                            int local = y - blocks[u[r]].first;
                            int p = a[h].first + local * nz[h] + (nz[h] == 1 ? 0 : z);
                            cost += i64(alpha[p]) + allowance[y];
                        }
                        i64 delta = cost - (d - 2) * D;
                        if (delta > 0)
                            throw runtime_error("Node budget exceeded at type " + to_string(i) +
                                                " with parameter " + to_string(z));
                        ++counts[d];
                        tight[d] += delta == 0;
                        excess[d] = max(excess[d], delta);
                    }
                };
                enumerate(enumerate, 0);
                CHECK(counts[d] - before == expected);
            }
        CHECK(orbits == 346);
        report(orbits, " successor orbits.");
        for (int d : {3, 4})
            report("Degree ", d, ", ", counts[d], " assignments, maximum budget excess ", excess[d],
                   ", ", tight[d], " tight.");
    }
    void check() const {
        buildGraph();
        nodes();
    }
};
