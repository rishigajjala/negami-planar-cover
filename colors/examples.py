"""Reconstruct selected walks and local equalities from the integer data alone."""
from array import array
from bisect import bisect_right
from hashlib import sha256
from itertools import accumulate
import lzma
from pathlib import Path
import sys

import catalog

if not __debug__ or sys.byteorder != "little":
    raise SystemExit("Use little-endian Python with assertions enabled.")

rows = list(catalog.catalog())
group = catalog.GROUP
labels = range(6)
neighbors = [{y for y in labels if y // 2 != x // 2} for x in labels]


def fits(left, right, change):
    a, x, flag, r = left
    b, y, bit, s = right
    y, s = change[y], tuple(change[z] for z in s)
    if a in "bs" and b in "bs":
        return ((y == r[0] if a == "b" else set(r + (y,)) == neighbors[x])
                and (x == s[0] if b == "b" else set(s + (x,)) == neighbors[y]))
    if x != y:
        return False
    if a == b == "d":
        return flag + bit == 1 and set(r + s) == neighbors[x]
    return a + b in ("tl", "lt") and r == s


partners, starts = {}, [0]
for _, _, _, port, _ in rows:
    if port not in partners:
        partners[port] = [(j, g) for j, row in enumerate(rows)
                          for g, p in enumerate(group) if fits(port, row[3], p)]
    starts.append(starts[-1] + len(partners[port]))
assert starts[-1] == 841392
back = [group.index(tuple(p.index(x) for x in labels)) for p in group]
where = {k: {pair: r for r, pair in enumerate(v)} for k, v in partners.items()}


def endpoints(e):
    i = bisect_right(starts, e) - 1
    j, g = partners[rows[i][3]][e - starts[i]]
    return i, j, g, starts[j] + where[rows[j][3]][i, back[g]]


table = memoryview(lzma.decompress(Path(__file__).with_name("charges.xz").read_bytes()))
assert sha256(table).hexdigest() == "8d3bf4d91d878fb3a90a2e4ba4f587edc480a75c3dd740c87690ee4b1963217b"
offset = 0


def read(n, code="i"):
    global offset
    width = {"i": 4, "H": 2}[code]
    end = offset + width * n
    values = table[offset:end].cast(code)
    offset = end
    assert len(values) == n
    return values


def sums(values):
    return list(accumulate(values, initial=0))


magic, D = read(2)
assert magic == 0x434f4c31 and D == 1610612736
n = read(len(rows), "H")
base = sums(n)
owner = read(starts[-1], "H")
width = read(base[-1], "H")
color = sums(width)
selector = sums(n[i] * n[r[2]] for i, r in enumerate(rows))
pick = read(selector[-1], "H")
allow = read(color[-1])
phases = [6 if len(r[4]) == 3 else 1 for r in rows]
angle = sums(phases[i] * n[i] * (color[base[r[2]+1]] - color[base[r[2]]])
             for i, r in enumerate(rows))
weight = read(angle[-1])
side = array("I", [0])
for i, row in enumerate(rows):
    for j, g in partners[row[3]]:
        e = len(side) - 1
        rev = starts[j] + where[rows[j][3]][i, back[g]]
        side.append(side[-1] + width[base[i]+owner[e]] * width[base[j]+owner[rev]])
rate = read(side[-1])
assert offset == len(table)


def chosen(i, a, b):
    j = rows[i][2]
    assert a < n[i] and b < n[j]
    return color[base[i]+a] + pick[selector[i]+a*n[j]+b]


def corner(i, a, y, z):
    j = rows[i][2]
    lo, hi = color[base[j]], color[base[j+1]]
    assert lo <= y < hi and 0 <= z < phases[i]
    return weight[angle[i]+(a*(hi-lo)+y-lo)*phases[i]+z]


def crossing(e, x, y):
    i, j, g, rev = endpoints(e)
    u, v = base[i]+owner[e], base[j]+owner[rev]
    assert color[u] <= x < color[u+1] and color[v] <= y < color[v+1]
    return rate[side[e]+(x-color[u])*width[v]+y-color[v]]


def walk(links):
    data, frame = [], group[0]
    for k, e in enumerate(links):
        _, i, _, prev = endpoints(links[k-1])
        j, _, g, _ = endpoints(e)
        assert j == rows[i][2]
        a, b = owner[prev], owner[e]
        h, word = rows[i][4][0]
        data.append((i, a, base[j]+b, chosen(i, a, b), group.index(frame),
                     [frame[x % 6] for x in word], [frame[x-6] for x in word if x >= 6]))
        frame = tuple(frame[group[h][group[g][x]]] for x in labels)
    print("Links", links)
    total, marks, letters = 0, [], []
    for k, (i, a, v, x, g, word, marked) in enumerate(data):
        w, e = data[(k+1) % len(data)][3], links[k]
        def value(y):
            return corner(i, a, y, 0) + crossing(e, y, w)
        y = min(range(color[v], color[v+1]), key=value)
        total += value(y)
        print(i, x, y, e, g, word, marked, corner(i,a,y,0), crossing(e,y,w), value(y))
        marks.extend(marked)
        letters.extend(word)
    print("Total", total, "difference", total-2*D, "final permutation", frame)
    return frame, marks, letters, total


def node(start, lists):
    d = rows[start][1]
    assert len(lists) == d
    types = [start]
    for _ in range(d):
        types.append(rows[types[-1]][2])
    assert types.pop() == start
    values = [chosen(i, a, b) for i, a, b in zip(types, lists, lists[1:] + lists[:1])]
    terms = [corner(i, a, y, 0) + allow[y] for i, a, y in zip(types, lists, values[1:] + values[:1])]
    assert sum(terms) == (d-2)*D
    print("Node", start, "lists", lists, "colors", values, "terms", terms, "sum", sum(terms))


def examples():
    i, j, _, rev = endpoints(0)
    x, y = color[base[i]+owner[0]], color[base[j]+owner[rev]]
    left, right = crossing(0,x,y), crossing(rev,y,x)
    assert left + right == allow[x] + allow[y] == 295882946
    print("Link and reverse", 0, rev, "colors", x, y, "sides", left, right, "ends", allow[x], allow[y])
    node(0, [2, 37, 5, 22])
    node(81, [0, 6, 7])
    print("Walk columns: type, start color, end color, link, permutation, word, marks, corner, link, sum")
    frame, marks, letters, total = walk([61560, 61561, 61561, 61560, 61560])
    assert not marks and letters == [2, 5, 3, 4, 0] and total == 3047415682 < 2*D
    assert frame == (0, 1, 3, 2, 5, 4)
    assert rows[147][2] == 139 and rows[147][3][0] == rows[139][3][0] == "d"
    frame, marks, letters, total = walk([39405, 51793, 39396, 34872])
    assert not marks and letters == [0, 3, 5, 2] and frame == group[0] and total == 2*D
    assert any(rows[endpoints(e)[0]][3][0] in "bs" for e in [39405, 51793, 39396, 34872])
    for seq in ([6, 4578, 65619, 66516, 65169, 66438],
                [12156, 4058, 5870, 13968],
                [234807, 731966, 224647, 164160]):
        frame, marks, _, total = walk(seq)
        assert frame == group[0] and sorted(marks) == list(labels) and total == 2*D
    frame, marks, _, total = walk([562962, 562990, 614082, 47322, 48028, 573114])
    assert frame == group[0] and total == 2*D
    assert marks[5:] + marks[:5] == list(map(int, "241350325401"))
    print("All examples verified.")


if __name__ == "__main__":
    examples()
