"""Independent checks of the geometric reduction in proof.md.

Run with Python 3.9 or newer and a C++20 compiler. No price table is used.
This script treats catalog.py as a black box. The compiled probe exposes
the ordered link relation tested by model.hpp.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, product
import os
from pathlib import Path
import shlex
import struct
from subprocess import check_call, check_output
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
source = HERE.parents[1] / "proof"
sampled = [*range(8, 81), *range(104, 110), 256, 257, 1024, 1025]


perms = sorted(
    tuple(i for ax, s in zip(order, signs) for i in (2 * ax + s, 2 * ax + 1 - s))
    for order in permutations(range(3))
    for signs in product(range(2), repeat=3)
)
assert len(set(perms)) == 48


def inv(g):
    return tuple(g.index(i) for i in range(6))


def tiles(kind, reverse):
    """Build without pre-specifying the boundary order, and use different initial labels."""
    if kind > 0:
        tiles = [(j + (j % 2), j + 1 - (j % 2), j + 2) for j in range(kind)]
        labels = [5, 3, 1]
        while len(labels) < kind + 2:
            labels.append(labels[-3] ^ 1)
    else:
        if kind == -1:
            labels = [3, 4, 1, 0, 2, 5]
            n = 3
        else:
            assert kind == -2
            labels = [3, 4, 2, 5, 1, 0, 1, 0]
            n = 4
        tiles = [tuple(range(n))]
        tiles.extend([((j + 1) % n, j, n + j) for j in range(n)])
    by_vertex = defaultdict(dict)
    for polygon in tiles:
        if reverse:
            polygon = polygon[::-1]
        for j, v in enumerate(polygon):
            r, s = polygon[(j + 1) % len(polygon)], polygon[j - 1]
            assert r not in by_vertex[v]
            by_vertex[v][r] = s
    nxt = {}
    rays = {}
    for x, m in by_vertex.items():
        (r,) = set(m) - set(m.values())
        nxt[x] = r
        R = [labels[r]]
        while r in m:
            r = m[r]
            R.append(labels[r])
            assert len(R) <= 4
        assert len(R) == len(m) + 1
        assert len(R) == len(set(R)) and all(c // 2 != labels[x] // 2 for c in R)
        rays[x] = tuple(R)
    ports = [v for v in by_vertex if len(rays[v]) < 4]
    assert len(ports) == (3 if kind in (1, -1) else 4)
    x = min(ports)
    shape = []
    seen = set()
    while x not in seen:
        assert x in ports
        seen.add(x)
        y = nxt[x]
        gap = []
        while y not in ports:
            assert y not in seen
            seen.add(y)
            gap.append((labels[y], 1))
            y = nxt[y]
        choices = (
            [("d", 1), ("d", 0), ("l", 0)]
            if len(rays[x]) == 2
            else [("s", 0), ("s", 1)]
        )
        shape.append(
            tuple(((k, labels[x], b, rays[x]), tuple(gap)) for k, b in choices)
        )
        x = y
    assert len(seen) == len(labels) and x == min(ports)
    return shape


def ordinary():
    # Fix a nonzero site label. Rotate to fix one ray and choose a mark explicitly.
    for order in permutations([1, 4, 5]):
        around = (0,) + order
        for block in [-1, 0, 1, 2, 3]:
            if block >= 0 and around[block] // 2 == around[(block + 1) % 4] // 2:
                continue
            for mark in range(4):
                if mark == block:
                    continue
                result = []
                for j in range(4):
                    if block >= 0 and (block + 1) % 4 == j:
                        continue
                    t = j == block
                    rays = (around[j], around[(j + 1) % 4]) if t else (around[j],)
                    result.append(
                        (
                            ("t" if t else "b", 2, 0, rays),
                            ((2, int(mark == (j + int(t)) % 4)),),
                        )
                    )
                yield tuple(result)


@lru_cache(None)
def frame_from_prefix(ids):
    candidates = [(tuple(g[i] for i in ids), g) for g in perms]
    candidates.sort()
    assert candidates[0][0] != candidates[1][0]
    return candidates[0][1]


def frame(row):
    """Choose the lexicographically least image under all 48 relabelings."""
    ids = []
    for (_, v, _, rs), gap in row:
        ids.extend([v, *rs])
        if len(set(i // 2 for i in ids)) == 3:
            return frame_from_prefix(tuple(ids))
        ids.extend(i for i, _ in gap)
    return frame_from_prefix(tuple(ids))


def normal(row, f):
    return tuple(
        ((k, f[x], b, tuple(f[r] for r in rs)), tuple((f[y], s) for y, s in gap))
        for (k, x, b, rs), gap in row
    )


def emit(row):
    (k, x, b, _), gap = row[0]
    (h, y, c, _), _ = row[1]
    R = []
    if k == "s":
        R.append(x + 6 * (1 - b))
    R.extend(i + 6 * s for i, s in gap)
    if h in "sd":
        R.append(y + 6 * c)
    return tuple(R)


def rots(row):
    return [row[j:] + row[:j] for j in range(len(row))]


def physical(kind):
    if kind == 0:
        yield from ordinary()
    else:
        for rev in [False, True]:
            yield from product(*tiles(kind, rev))


def read_catalog(public_text):
    raw = public_text.decode().splitlines()
    assert int(raw[0]) == len(raw) - 1
    R = []
    for row in raw[1:]:
        it = iter(row.split())

        def i():
            return int(next(it))

        k, deg, succ = i(), i(), i()
        port = (next(it), i(), i(), tuple(i() for _ in range(i())))
        data = tuple((i(), tuple(i() for _ in range(i()))) for _ in range(i()))
        assert next(it, None) is None
        R.append((k, deg, succ, port, data))
    return R


def rel(g, h):
    return perms.index(tuple(g[j] for j in inv(h)))


def check_disks(rows):
    """Compare every rooted key and its successor, word and exit frame."""
    base = {}
    raw = 0
    for k in range(-2, 10):
        for row in physical(k):
            cuts = rots(row)
            F = [frame(t) for t in cuts]
            normalized = [normal(t, f) for t, f in zip(cuts, F)]
            for j, (normalrow, f) in enumerate(zip(normalized, F)):
                raw += 1
                key = (k, normalrow)
                j1 = (j + 1) % len(row)
                reference = (
                    len(row),
                    (k, normalized[j1]),
                    normalrow[0][0],
                    rel(f, F[j1]),
                    emit(normalrow),
                )
                assert key not in base or base[key] == reference
                base[key] = reference
    keys = sorted(base)
    lookup = {key: i for i, key in enumerate(keys)}
    assert len(rows) == len(keys) == 1245
    bykind = Counter(k for k, _ in keys)
    print(
        "unreduced root descriptions",
        raw,
        "distinct",
        len(keys),
        sorted(bykind.items()),
        flush=True,
    )
    for key in keys:
        k, d = key
        deg, succ, port, change, word = base[key]
        assert rows[lookup[key]][:4] == (k, deg, lookup[succ], port)
        data = rows[lookup[key]][-1]
        assert len(data) == (3 if k >= 8 and d[0][1] else 1)
        assert data[0] == (change, word)
    roots = banks = ends = 0
    for m in sampled:
        basekind = 8 + m % 2
        turns, phase = divmod((m - basekind) // 2, 3)
        shorts = list(physical(basekind))
        longs = list(physical(m))
        assert len(shorts) == len(longs) == 72
        for short, long in zip(shorts, longs):
            cuts = rots(long)
            F = [frame(t) for t in cuts]
            for j, (s, t) in enumerate(zip(rots(short), cuts)):
                key = (basekind, normal(s, frame(s)))
                row = rows[lookup[key]]
                f = F[j]
                roots += 1
                assert normal((t[0],), f)[0][0] == row[3]
                data = row[4]
                e, encoded = data[phase if len(data) > 1 else 0]
                assert e == rel(f, F[(j + 1) % len(F)])
                w = tuple(f[z % 6] + 6 * (z // 6) for z in emit(t))
                if len(data) == 1:
                    assert encoded == w
                    ends += 1
                else:
                    banks += 1
                    fixed = tuple(z for z in encoded if z >= 6)
                    marked = tuple(z for z in w if z >= 6)
                    assert fixed + fixed[-3:] * turns == marked
                    assert (
                        len(fixed) >= 3 + phase
                        and len(set(z // 2 for z in fixed[:3])) == 3
                    )
                    if turns == 0:
                        assert encoded == w
                    else:
                        reduced = fixed + fixed[-3:]
                        assert reduced[:3] == marked[:3] and reduced[-3:] == marked[-3:]
                        assert len(reduced) >= 6
    print(
        "tested strip lengths",
        len(sampled),
        "roots",
        roots,
        "banks",
        banks,
        "ends",
        ends,
        flush=True,
    )


def check_links(rows, compiled):
    """Enumerate original rotations before comparing against the C++ relation."""
    actual = [x for (x,) in struct.iter_unpack("=I", compiled)]
    n = len(rows)
    ports = [row[3] for row in rows]

    def neighbors(x):
        return set(range(6)) - {x, x ^ 1}

    bare = {}
    local = defaultdict(set)
    for x in range(6):
        for o in permutations(neighbors(x)):
            for mark in range(4):
                for flags in product(range(2), repeat=4):
                    if flags[mark]:
                        continue
                    if any(
                        flags[k] and o[k] // 2 == o[(k + 1) % 4] // 2 for k in range(4)
                    ):
                        continue
                    # Use consecutive triangles as components. Start after a fixed mark.
                    blocks = []
                    seq = [(mark + r) % 4 for r in range(1, 5)]
                    B = []
                    for j in seq:
                        B.append(o[j])
                        if not flags[j]:
                            blocks.append((tuple(B), j == mark))
                            B = []
                    assert not B
                    lengths = sorted(len(T) for T, _ in blocks)
                    if lengths in [[1, 1, 1, 1], [1, 1, 2]]:
                        for T, b in blocks:
                            if len(T) == 1:
                                bare[("b", x, 0, T)] = (x, T[0])
                            else:
                                kinds = "tl"
                                for a, c in [kinds, kinds[::-1]]:
                                    local[(a, x, 0, T)].add((c, x, 0, T))
                    elif lengths == [1, 3]:
                        (a, ma), (T, b) = sorted(blocks, key=lambda p: len(p[0]))
                        bare[("s", x, int(b), T)] = (x, a[0])
                    elif lengths == [2, 2]:
                        for (U, b), (V, c) in [blocks, blocks[::-1]]:
                            local["d", x, int(b), U].add(("d", x, int(c), V))
                    else:
                        assert lengths == [4]
    for p, (x, y) in bare.items():
        for q, (a, b) in bare.items():
            if (x, y) == (b, a):
                local[p].add(q)
    assert len(local) == 312
    by_port = defaultdict(list)
    for j, (k, x, b, rays) in enumerate(ports):
        for a, f in enumerate(perms):
            p = (k, f[x], b, tuple(f[z] for z in rays))
            assert p in local, p
            by_port[p].append(j * 48 + a)
    expected = []
    families = Counter()
    for i, p in enumerate(ports):
        for q in local[p]:
            families[p[0] + q[0]] += len(by_port[q])
            expected.extend(i * n * 48 + v for v in by_port[q])
    expected.sort()
    assert len(actual) == 841392 and actual == expected

    # Reconstruct the geometric part of Appendix A.5 from the relation.
    frame = perms[0]
    emitted = []
    for link in [61560, 61561, 61561, 61560, 61560]:
        pair, change = divmod(expected[link], 48)
        tail, head = divmod(pair, n)
        assert head == 147 and tail == rows[head][2]
        ((exit_id, word),) = rows[head][-1]
        emitted.extend(frame[x] for x in word)
        frame = tuple(frame[perms[exit_id][x]] for x in perms[change])
    assert emitted == [2, 5, 3, 4, 0]
    assert frame == (0, 1, 3, 2, 5, 4)

    print(
        "ambient ports",
        len(local),
        "ambient legal ordered pairs",
        sum(len(v) for v in local.values()),
        "rooted ordered links",
        len(actual),
        "by family",
        sorted(families.items()),
        flush=True,
    )


@lru_cache(None)
def scalar(letter, state):
    """Read one mark, skipping or starting while idle and closing on the sixth distinct mark."""
    out = set()
    for before, count in state:
        if not before:
            out.add((0, count))
        if before >> letter & 1:
            continue
        v = before | (1 << letter)
        out.add((0, count + 1) if v == 63 else (v, count))
    return frozenset(out)


def expand(s, m):
    live = frozenset([(m, 0)])
    for x in s:
        live = scalar(x, live)
    return live


def bits(s):
    return sum(1 << x for x in set(s))


def chunk(s, m):
    """Apply the three corner rules from Section 7.1."""
    k = min(3, len(s))
    if not m:
        return {(bits(s[len(s) - j :]), 0) for j in range(k + 1)}
    r = set()
    if len(s) <= 3 and not m & bits(s) and (m | bits(s)) != 63:
        r.add((m | bits(s), 0))
    for j in range(1, k + 1):
        if m == 63 ^ bits(s[:j]):
            for h in range(min(k, len(s) - j) + 1):
                r.add((bits(s[len(s) - h :]), 1))
    return r


def check_masks(rows):
    tests = set()
    printed = 0
    for _, _, _, _, data in rows:
        for ph, (_, w) in enumerate(data):
            s = tuple(x - 6 for x in w if x >= 6)
            if ph:
                assert len(s) > 3
            if len(data) == 3:
                assert len(s) >= 3
            for periods in [0, 1, 2, 3, 4, 5, 10, 35, 1024] if len(data) == 3 else [0]:
                original = s + s[-3:] * periods
                visible = s + s[-3:] * int(bool(periods))
                tests.add((original, visible))
                printed += 1
    long = 0
    for a, b in tests:
        assert len(set(a)) <= 3
        if a != b:
            long += 1
        for m in range(63):
            fast = chunk(b, m)
            direct = expand(a, m)
            assert fast == direct, (a, b, m, fast, direct)
    print(
        "corner version/period combinations",
        printed,
        "unique raw+shortened words",
        len(tests),
        "changed by compression",
        long,
        "pairs of words and proper incoming masks",
        len(tests) * 63,
        "max raw length",
        max(len(a) for a, b in tests),
        flush=True,
    )


def main():
    if not __debug__:
        raise SystemExit("Use Python without -O to retain assertions")
    public = check_output([sys.executable, "-B", str(source / "catalog.py")])
    rows = read_catalog(public)
    check_disks(rows)
    check_masks(rows)
    with TemporaryDirectory(prefix="negami-geometry-") as tmp:
        cxx = shlex.split(os.environ.get("CXX", "c++"))
        for name in ["links", "intervals"]:
            exe = Path(tmp) / name
            check_call(
                [
                    *cxx,
                    "-std=c++20",
                    "-O3",
                    "-I",
                    str(source),
                    str(HERE / (name + ".cpp")),
                    "-o",
                    str(exe),
                ]
            )
            if name == "links":
                check_links(rows, check_output([str(exe)], input=public))
            else:
                check_call([str(exe)])
    print("Independent geometry checks passed.")


if __name__ == "__main__":
    main()
