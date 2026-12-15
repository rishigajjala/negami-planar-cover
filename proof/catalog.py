"""Construct all rooted disks, up to a single simultaneous change of labels.

A disk is a list of (port, gap) pairs in positive cyclic order. A port is
(kind, site label, bit, ordered tuple of labels on the rays). The gap
lists the explicitly retained (label, mark) pairs before the next port.
"""
from itertools import permutations, product
import sys

GROUP = [p for p in permutations(range(6))
         if all(p[x ^ 1] == (p[x] ^ 1) for x in range(6))]


def normalize(disk):
    """Return the normal form and the permutation taking it to this disk."""
    labels = {}
    def label(x):
        if x not in labels:
            labels[x] = len(labels)
            labels[x ^ 1] = len(labels)
        return labels[x]
    result = []
    for (kind, x, bit, rays), inside in disk:
        port = kind, label(x), bit, tuple(map(label, rays))
        gap = tuple((label(z), mark) for z, mark in inside)
        result.append((port, gap))
    assert len(labels) == 6
    return tuple(result), tuple(labels)


def rotate(disk):
    return disk[1:] + disk[:1]


def reflect(disk):
    result = []
    for j in range(len(disk)):
        kind, x, bit, rays = disk[-j][0]
        port = kind, x, bit ^ int(kind in 'ds'), rays[::-1]
        result.append((port, disk[-j-1][1][::-1]))
    return tuple(result)


def ordinary():
    # Start at the first ray after the marked sector.
    for order in permutations([2, 3, 4, 5]):
        singles = [('b', 0, 0, (x,)) for x in order]
        for j in [-1, 0, 1, 2]:
            ports = singles.copy()
            if j >= 0:
                x, y = order[j:j+2]
                if x // 2 == y // 2:
                    continue
                ports[j:j+2] = [('t', 0, 0, (x, y))]
            yield tuple((p, ((0, int(i == len(ports)-1)),))
                        for i, p in enumerate(ports))


def strip(m):
    """List its exposed boundary in order. A three-ray port is a shoulder."""
    lab = [int('024135'[i % 6]) for i in range(m+2)]
    tour = list(range(0, m+2, 2)) + list(reversed(range(1, m+2, 2)))
    disk = []
    for j, v in enumerate(tour):
        if 2 <= v < m:
            continue
        a, b = tour[(j+1) % (m+2)], tour[j-1]
        rays = [lab[a], lab[b]]
        if m >= 2 and v not in (0, m+1):
            middle = [w for w in range(m+2) if 0 < abs(w-v) <= 2 and w not in (a, b)]
            assert len(middle) == 1
            rays.insert(1, lab[middle[0]])
        gap = []
        for w in tour[j+1:]:
            if w < 2 or w >= m:
                break
            gap.append((lab[w], 1))
        disk.append((tuple(rays), lab[v], tuple(gap)))
    return disk


def polygon(kind):
    if kind > 0:
        return strip(kind)
    if kind == -1:                         # claw
        tips, between = [5, 1, 3], [2, 4, 0]
    if kind == -2:                         # four triangles and a square
        tips, between = [4, 5, 4, 5], [2, 1, 3, 0]
    return [((between[i], between[i-1]), tip, ((between[i], 1),))
            for i, tip in enumerate(tips)]


def disks():
    for d in ordinary():
        yield 0, [d]
    # In a long family enumerate all phases, plus a second period as a check.
    for k in [-2, -1, *range(1, 10)]:
        family = [polygon(k + 2*r) for r in range(6 if k >= 8 else 1)]
        options = [[('s', 0), ('s', 1)] if len(rays) == 3 else
                   [('l', 0), ('d', 0), ('d', 1)] for rays, _, _ in family[0]]
        for flags in product(*options):
            row = []
            for d in family:
                assert len(d) == len(flags)
                row.append(tuple(((t, x, u, rays), gap)
                                 for ((rays, x, gap), (t, u)) in zip(d, flags)))
            yield k, row
            yield k, list(map(reflect, row))


def messages(d):
    (t, x, u, _), gap = d[0]
    z, y, v, _ = d[1][0]
    return (((x, 1-u),) if t == 's' else ()) + gap + (((y, v),) if z in 'sd' else ())


def catalog():
    families = {}
    for k, d in disks():
        for _ in range(len(d[0])):
            versions = tuple(normalize(a)[0] for a in d)
            key = (k, versions[0])
            assert key not in families or families[key] == versions
            families[key] = versions
            d = list(map(rotate, d))
    keys = sorted(families)
    ids = {key: j for j, key in enumerate(keys)}
    for k, d in keys:
        variants = families[k, d]
        next_id = ids[k, normalize(rotate(d))[0]]
        data = []
        for r, a in enumerate(variants):
            assert a[0][0] == d[0][0]
            following, g = normalize(rotate(a))
            assert following == families[keys[next_id]][r]
            word = tuple(x + 6*bit for x, bit in messages(a))
            data.append((GROUP.index(g), word))
        long_side = k >= 8 and bool(d[0][1])
        if long_side:
            for (g, u), (h, v) in zip(data[:3], data[3:]):
                a = tuple(i for i in u if i >= 6)
                b = tuple(i for i in v if i >= 6)
                assert g == h and len(a) >= 3 and b == a + a[-3:]
                assert tuple(i for i in u if i < 6) == tuple(i for i in v if i < 6)
            data = data[:3]
        else:
            assert all(x == data[0] for x in data)
            data = data[:1]
        yield k, len(d), next_id, d[0][0], data


def write(file):
    rows = list(catalog())
    assert len(rows) == 1245
    print(len(rows), file=file)
    for k, degree, nxt, (t, x, u, rays), data in rows:
        print(k, degree, nxt, t, x, u, len(rays), *rays, len(data), end=' ', file=file)
        for g, word in data:
            print(g, len(word), *word, end=' ', file=file)
        print(file=file)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    write(sys.stdout)
