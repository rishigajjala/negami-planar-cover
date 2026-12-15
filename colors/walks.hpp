#pragma once
#include "model.hpp"

namespace cover {

// A link record chooses a block at its tail. At a port in block u
// followed by a port in block v the node uses the color choice(u,v)
// in u. For every such pair we include one angular arc to each color
// of v. There is no guessing condition on the second color here.
struct Walks {
    struct Arc {
        int u, v, number; // angle price offset, or minus one minus link number
        Cost lower;
    };
    Model& m;
    Cost cap, gamma;
    int pre = 0, vertices = 0;
    vector<Arc> edges;
    vector<int> type, begin, row, blocks;
    vector<Price> allowance, prices;

    Walks(Model& model, std::istream& f) : m(model), cap(2 * m.D), gamma((cap + 35) / 36) {
        auto sizes = read<Small>(f, m.types);
        blocks = {0};
        for (int n : sizes) {
            check(n > 0 && n <= 200, "number of blocks");
            blocks.push_back(blocks.back() + n);
        }
        auto choice = read<Small>(f, m.link.size());
        vector<int> tail;
        for (int j = 0; j < int(m.link.size()); ++j) {
            int i = m.link[j].i;
            check(choice[j] < sizes[i], "link block");
            tail.push_back(blocks[i] + choice[j]);
        }
        auto width = read<Small>(f, blocks.back());
        vector<int> color{0};
        for (int n : width) {
            check(n > 0 && n <= 512, "block width");
            color.push_back(color.back() + n);
        }
        pre = color.back();
        vertices = 2 * pre;
        check(blocks.back() == 25069 && pre == 35230, "block and color counts");
        int pairs = 0;
        for (int i = 0; i < m.types; ++i) {
            begin.push_back(color[blocks[i]]);
            type.insert(type.end(), color[blocks[i + 1]] - color[blocks[i]], i);
            pairs += sizes[i] * sizes[m.disk[i].next];
        }
        begin.push_back(pre);
        check(pairs == 926880, "selector count");
        auto selector = read<Small>(f, pairs);
        allowance = read<Price>(f, pre);
        check(*std::min_element(allowance.begin(), allowance.end()) >= 0, "negative end");
        int p = 0, index = 0;
        for (int i = 0; i < m.types; ++i) {
            row.push_back(int(edges.size()));
            int j = m.disk[i].next;
            for (int u = blocks[i]; u < blocks[i + 1]; ++u) {
                for (int v = blocks[j]; v < blocks[j + 1]; ++v) {
                    int a = selector[p++];
                    check(a < width[u], "selected color");
                    for (int y = color[v]; y < color[v + 1]; ++y) {
                        check(index < 100000000, "table size");
                        edges.push_back({color[u] + a, pre + y, index, 0});
                        index += m.disk[i].bank() ? 6 : 1;
                    }
                }
            }
        }
        row.push_back(m.angles = int(edges.size()));
        check(m.angles == 1574390 && index == 2912340, "corner counts");
        prices = read<Price>(f, index);
        for (auto& e : edges) {
            e.lower = prices[e.number];
            if (m.disk[type[e.u]].bank())
                for (int z = 1; z < 6; ++z)
                    e.lower = min(e.lower, Cost(prices[e.number + z]));
            check(e.lower >= gamma, "angular minimum");
        }
        vector<int> start;
        for (int j = 0; j < int(m.link.size()); ++j) {
            start.push_back(int(edges.size()));
            int u = tail[j], v = tail[m.link[j].reverse];
            for (int x = color[u]; x < color[u + 1]; ++x)
                for (int y = color[v]; y < color[v + 1]; ++y) {
                    check(edges.size() < 100000000, "too many link arcs");
                    edges.push_back({pre + x, y, -1 - j, 0});
                }
        }
        check(edges.size() - m.angles == 1086557, "number of link payments");
        auto fee = read<Price>(f, edges.size() - m.angles);
        check(f.peek() == std::char_traits<char>::eof(), "unread bytes");
        for (int j = 0; j < int(fee.size()); ++j) {
            check(fee[j] >= 0, "negative link payment");
            edges[m.angles + j].lower = fee[j];
        }
        for (int j = m.angles; j < int(edges.size()); ++j) {
            auto& e = edges[j];
            int t = -1 - e.number, r = m.link[t].reverse;
            int u = tail[t], v = tail[r], x = e.u - pre, y = e.v;
            int k = start[r] + (y - color[v]) * width[u] + x - color[u];
            auto& opposite = edges[k];
            check(opposite.v == x && opposite.u == pre + y && opposite.number == -1 - r, "reverse");
            check(e.lower + opposite.lower <= Cost(allowance[x]) + allowance[y], "link budget");
        }
        cout << "rooted disks " << m.types << ", directed links " << m.link.size() << ", blocks "
             << blocks.back() << ", pairs " << pairs << ", colors " << pre << endl;
        cout << "angle arcs " << m.angles << " (" << prices.size() << " prices), link arcs "
             << fee.size() << ", D " << m.D << ", minimum angle "
             << *std::min_element(prices.begin(), prices.end()) << endl;
    }

    Cost charge(const Arc& e, int z) const {
        if (e.number < 0)
            return e.lower;
        return prices[e.number + (m.disk[type[e.u]].bank() ? z : 0)];
    }
    int frame(const Arc& e, int z) const {
        return e.number < 0 ? m.link[-1 - e.number].g : m.disk[type[e.u]].message(z).exit;
    }

    // Maximize the payment on a walk once around each node. The length
    // is the degree even if rotation has a shorter period at this node.
    void nodes() const {
        vector<bool> seen(m.types);
        vector<Cost> dist(pre), step(pre);
        Cost assignments = 0, cases = 0, relaxations = 0, worst = -infinity;
        for (int seed = 0; seed < m.types; ++seed)
            if (!seen[seed]) {
                int d = m.disk[seed].degree;
                check(d == 3 || d == 4, "degree");
                int r = seed, i = seed;
                Cost products = 1;
                for (int j = 0; j < d; ++j) {
                    seen[i] = true;
                    if (begin[i + 1] - begin[i] < begin[r + 1] - begin[r])
                        r = i;
                    products *= blocks[i + 1] - blocks[i];
                    i = m.disk[i].next;
                }
                check(i == seed, "rotation");
                for (int z = 0; z < (m.disk[r].kind >= 8 ? 6 : 1); ++z) {
                    assignments += products;
                    ++cases;
                    for (int x = begin[r]; x < begin[r + 1]; ++x) {
                        std::fill(dist.begin() + begin[r], dist.begin() + begin[r + 1], -infinity);
                        dist[x] = 0;
                        i = r;
                        for (int j = 0; j < d; ++j) {
                            int k = m.disk[i].next;
                            std::fill(step.begin() + begin[k], step.begin() + begin[k + 1],
                                      -infinity);
                            for (int a = row[i]; a < row[i + 1]; ++a) {
                                auto& e = edges[a];
                                if (dist[e.u] == -infinity)
                                    continue;
                                int y = e.v - pre;
                                step[y] = max(step[y], dist[e.u] + charge(e, z) + allowance[y]);
                                ++relaxations;
                            }
                            dist.swap(step);
                            i = k;
                        }
                        worst = max(worst, dist[x] - (d - 2) * m.D);
                        check(worst <= 0, "node budget");
                    }
                }
            }
        check(assignments == 2349036154LL && cases == 736, "node products");
        cout << "node cases " << cases << ", assignments " << assignments << ", updates "
             << relaxations << ", maximum excess " << worst << ", t=" << elapsed() << endl;
    }
};
} // namespace cover
