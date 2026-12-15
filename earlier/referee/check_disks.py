"""Compare directly labeled disks with traversals of the supplied catalog."""
from collections import Counter, defaultdict
from itertools import permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "proof"))
import catalog

if not __debug__:
    raise SystemExit("Enable assertions.")

rows = list(catalog.catalog())
labels = range(6)
group = [p for p in permutations(labels) if all(p[x ^ 1] == p[x] ^ 1 for x in labels)]
neighbors = [{y for y in labels if y // 2 != x // 2} for x in labels]
choices = defaultdict(list)
covered, totals = set(), Counter()


def move(p, port):
    name, x, bit, rays = port
    return name, p[x], bit, tuple(p[a] for a in rays)


for i, (kind, _, _, port, _) in enumerate(rows):
    for p in group:
        choices[kind, move(p, port)].append((p, i))


def test(kind, records):
    # Compare each complete tour in its physical labels. No normalizer is used.
    base = kind if kind < 8 else 8 + kind % 2
    repeats, phase = divmod((kind - base) // 2, 3)
    matches = []
    for start, root in choices[base, records[0][0]]:
        p, i, used = start, root, []
        for port, letters in records:
            key, degree, nxt, local, variants = rows[i]
            if key != base or degree != len(records) or move(p, local) != port:
                break
            g, raw = variants[phase if len(variants) == 3 else 0]
            emitted = [p[v % 6] + 6 * (v // 6) for v in raw]
            if repeats and len(variants) == 3:
                end = max(a for a, v in enumerate(emitted) if v >= 6) + 1
                emitted[end:end] = emitted[end - 3:end] * repeats
            if emitted != letters:
                break
            used.append(i)
            p, i = tuple(p[x] for x in group[g]), nxt
        else:
            assert (p, i) == (start, root)
            matches.append(used)
    assert len(matches) == 1, (kind, records[0][0], len(matches))
    covered.update(matches[0])
    totals[min(1, kind)] += 1


def disk(kind, colors, polygons, root):
    # An oriented face gives the next ray in the interior at each vertex.
    turns = [{} for _ in colors]
    for face in polygons:
        for j, v in enumerate(face):
            a, b = face[(j + 1) % len(face)], face[j - 1]
            assert a not in turns[v]
            turns[v][a] = b
    rays = []
    for v, fan in enumerate(turns):
        start, = set(fan) - set(fan.values())
        run = [start]
        while run[-1] in fan:
            run.append(fan[run[-1]])
        assert len(run) == len(fan) + 1 == len(set(run))
        assert {colors[x] for x in run} <= neighbors[colors[v]]
        rays.append(run)
    slots, gaps, options, seen = [], [], [], set()
    v = root
    while v not in seen:
        seen.add(v)
        if len(rays[v]) == 4:
            gaps[-1].append(6 + colors[v])
        else:
            slots.append(v)
            gaps.append([])
            options.append({2: (("l", 0), ("d", 0), ("d", 1)),
                            3: (("s", 0), ("s", 1))}[len(rays[v])])
        w = rays[v][0]
        assert rays[w][-1] == v
        v = w
    assert v == root and len(seen) == len(colors)
    for flags in product(*options):
        records = []
        for j, x in enumerate(slots):
            k = (j + 1) % len(slots)
            name, bit = flags[j]
            other, flag = flags[k]
            port = name, colors[x], bit, tuple(colors[y] for y in rays[x])
            letters = [colors[x] + 6 * (1 - bit)] if name == "s" else []
            letters.extend(gaps[j])
            if other in ("s", "d"):
                letters.append(colors[slots[k]] + 6 * flag)
            records.append((port, letters))
        test(kind, records)


# All retained sites, starting immediately after their mark.
for x in labels:
    for rays in permutations(neighbors[x]):
        for j in (-1, 0, 1, 2):
            ports = [("b", x, 0, (y,)) for y in rays]
            if j >= 0:
                if rays[j + 1] not in neighbors[rays[j]]:
                    continue
                ports[j:j + 2] = [("t", x, 0, rays[j:j + 2])]
            test(0, [(a, [x + 6 * (k == len(ports) - 1)]) for k, a in enumerate(ports)])


# Attach one opposite triangle to each side of a central triangle or square.
quad_counts = Counter()
for n in (3, 4):
    faces = [tuple(range(n))] + [((i + 1) % n, i, i + n) for i in range(n)]
    for rim in permutations(labels, n):
        if any(rim[i] not in neighbors[rim[i - 1]] for i in range(n)):
            continue
        axes = len({x // 2 for x in rim})
        if n == 4:
            quad_counts[axes] += 1
        for tips in product(*(neighbors[rim[i]] & neighbors[rim[(i + 1) % n]] for i in range(n))):
            if all({rim[i - 1], rim[(i + 1) % n], tips[i - 1], tips[i]} == neighbors[rim[i]]
                   for i in range(n)):
                if n == 4:
                    assert axes == 2 and tips[:2] == tips[2:]
                disk(2 - n, rim + tips, faces, n)
assert quad_counts == {2: 24, 3: 96}


# Attach alternatingly oriented triangles. Derive colors by the shared edge rule.
for m in [*range(1, 101), 1007, 2008, 10013]:
    colors = [1, 5, 2]
    for _ in range(m - 1):
        colors.append(colors[-3] ^ 1)
    for flip in (0, 1):
        faces = [(j, j + 1, j + 2)[::(-1 if j % 2 == flip else 1)] for j in range(m)]
        disk(m, colors, faces, 0)

assert totals == {-2: 3888, -1: 1296, 0: 432, 1: 7398}
assert covered == set(range(len(rows)))
print("Matches by kind (all strips pooled at 1)", dict(totals))
print("Decorated tours with exactly one match", sum(totals.values()))
print("Rooted rows used", len(covered))
