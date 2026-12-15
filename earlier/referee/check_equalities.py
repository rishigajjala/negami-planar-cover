"""Small exact witnesses for the link, node and face bounds in the proof.

Use Python 3.9 or later. These examples diagnose indexing and arithmetic.
The proof uses the full universal checks in the other two programs.
"""
from bisect import bisect_right
from itertools import accumulate
from check_frame import (
    D, angles, bank_prices, fee, group, incoming, labels, link, outgoing,
    partners, read, rows, side, starts, state, states, theta, tokens,
)

end_first, end_size = read(tokens, "H"), read(tokens, "H")
end_begin = list(accumulate(end_size, initial=0))
end_data = read(end_begin[-1])
variable = list(accumulate((angles[i + 1] - angles[i] if len(row[4]) == 3 else 0
                            for i, row in enumerate(rows)), initial=0))
assert variable[-1] == 1180258

def end(a, c):
    assert end_first[a] <= c < end_first[a] + end_size[a]
    return end_data[end_begin[a] + c - end_first[a]]

def endpoints(e):
    i = bisect_right(starts, e) - 1
    j, g = partners[rows[i][3]][e - starts[i]]
    inv = group.index(tuple(group[g].index(x) for x in labels))
    return i, j, g, link(j, i, inv)

def angle(i, u, v):
    j = rows[i][2]
    assert 0 <= u < states[i] and 0 <= v < states[j]
    return angles[i] + states[j] * u + v

def available(i, u):
    j, = (k for k, row in enumerate(rows) if row[2] == i)
    before = {outgoing[angle(j, w, u)] for w in range(states[j])}
    after = {incoming[angle(i, u, w)] for w in range(states[rows[i][2]])}
    return before, after

def rectangle():
    i, j, _, rev = endpoints(0)
    a, b, c, d = 3, 1, 277, 275
    x, y = available(i, state[0])
    assert a in x and c in y
    x, y = available(j, state[rev])
    assert d in x and b in y
    f = side(a, b), side(d, c)
    g = end(a, c), end(d, b)
    assert sum(f) == sum(g) == 13374556
    print("Link 0. Face entries", f, "and end entries", g, "both sum to", sum(f))

def node(i, chosen):
    start, d = i, len(chosen)
    assert rows[i][1] == d
    H = []
    for a, b in zip(chosen, chosen[1:] + chosen[:1]):
        H.append(angle(i, a, b))
        i = rows[i][2]
    assert i == start
    costs = [theta[a] + end(outgoing[a], incoming[b]) for a, b in zip(H, H[1:] + H[:1])]
    assert sum(costs) == (d - 2) * D
    print("Root", start, "angles", H, "angle plus end", costs, "sum", sum(costs))

def face(mode, edges, options=None):
    if options is None:
        options = [0] * len(edges)
    H, words, charges, shifts, kinds = [], [], [], [], []
    frame = group[0]
    for j, e in enumerate(edges):
        _, i, _, rev = endpoints(edges[j - 1])
        k, _, g, _ = endpoints(e)
        assert k == rows[i][2]
        h = angle(i, state[rev], state[e])
        H.append(h)
        z = options[j]
        data = rows[i][4]
        assert z == 0 or len(data) == 3 and 0 < z < 6
        rotation, original = data[z % 3]
        marked = [frame[x - 6] for x in original if x >= 6]
        if z >= 3:
            marked.extend(marked[-3:])
        words.append(marked if mode else [frame[x] for x in original])
        if mode == 0:
            assert not marked
        shifts.append(group.index(frame))
        kinds.append(rows[i][3][0])
        value = theta[h] if not z else bank_prices[z - 1][variable[i] + h - angles[i]]
        charges.append((value, fee[e]))
        frame = tuple(frame[group[rotation][group[g][x]]] for x in labels)
    assert frame == group[0]
    letters = sum(words, [])
    if mode == 0:
        assert len(set(letters)) >= 4 and set(kinds) & set("bs")
    elif mode <= 3:
        assert max(map(len, words)) == mode and sorted(letters) == list(labels)
    else:
        assert len(letters) >= 12
        twice = letters + letters
        assert any(len(set(twice[a:a + 6])) == len(set(twice[b:b + 6])) == 6
                   for a in range(len(letters)) for b in range(a + 6, a + len(letters) - 5))
        assert len({letters.count(i) for i in labels}) == 1
    terms = [(*values, side(outgoing[a], incoming[b]))
             for a, b, values in zip(H, H[1:] + H[:1], charges)]
    total = sum(map(sum, terms))
    assert total == 2 * D
    if mode == 4:
        assert shifts == [0, 21, 35, 13, 27, 40]
        assert H == [5121471, 5120552, 5301332, 473494, 463132, 4867549]
        assert words == [[2, 5], [4, 0], [1, 2, 4], [1], [3], [5, 0, 3]]
        assert letters[5:] + letters[:5] == list(map(int, "241350325401"))
        assert list(map(sum, terms)) == [
            598102303, 471142084, 621922772, 595878649, 397690163, 536489501
        ]
    print("Face mode", mode, "angles", H, "edges", edges)
    print("  Frames", shifts, "letters by corner", words)
    print("  Terms", terms, "sum", total)

if __name__ == "__main__":
    rectangle()
    node(81, [1, 26, 29])
    node(0, [0, 0, 0, 0])
    face(0, [39405, 51793, 39396, 34872])
    face(1, [6, 4578, 65619, 66516, 65169, 66438])
    face(2, [12156, 4058, 5870, 13968])
    face(3, [234807, 731966, 224647, 164160])
    face(4, [562962, 562990, 614082, 47322, 48028, 573114])
