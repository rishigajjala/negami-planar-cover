"""Exercise catalog traces on complete synthetic ribbon graphs.

The maps have the correct four-ray rotations, peripheral neighbor labels and
one mark at each original site. Each triangle tile and chosen square is
facial. Extra faces need not obey the geometry of a planar cover, or have
balanced marks. There is no assumption on genus. The test compares the
other faces, dart by dart, before and after all the splits and contractions.
"""
from collections import Counter, defaultdict
from itertools import permutations, product as choices
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "colors"))
import catalog

if not __debug__:
    raise SystemExit("Enable assertions")

rows = list(catalog.catalog())
labels = range(6)
group = [p for p in permutations(labels) if all((p[i] ^ 1) == p[i ^ 1] for i in labels)]
nbr = [{j for j in labels if j // 2 != i // 2} for i in labels]
identity = tuple(labels)

def product(a, b):
    return tuple(a[x] for x in b)
def rel(a, b):
    return tuple(a.index(x) for x in b)
def letter(p, x):
    return p[x % 6] + 6 * (x >= 6)

# Invert the supplied catalog by the tour of ports and the locations of the long
# banks. At a retained vertex the marked gap must also be specified.
idx = {}
for start, (kind, degree, *_) in enumerate(rows):
    for phase in range(3 if kind >= 8 else 1):
        for p in group:
            tour, trace, i, f = [], [], start, p
            for _ in range(degree):
                k, d, j, (t, x, bit, rays), variants = rows[i]
                assert (k, d) == (kind, degree)
                move, w = variants[phase % len(variants)]
                special = int((kind == 0 and w[0] >= 6) or len(variants) == 3)
                tour.append((t, f[x], bit, tuple(f[y] for y in rays), special))
                trace.append((i, f, tuple(letter(f, c) for c in w)))
                f, i = product(f, group[move]), j
            assert (f, i) == (p, start)
            key = kind, phase, tuple(tour)
            assert key not in idx
            idx[key] = trace

# One regression case. The two banks of a strip can occupy different
# corners despite identical ambient ports. Preserve the intervening gaps.
port_list = (('d', 0, 0, (2, 4)), ('s', 2, 0, (1, 4, 0)),
             ('d', 1, 0, (4, 2)), ('s', 4, 0, (0, 2, 1)))
example = {}
for parity in (0, 1):
    tour = tuple(u + ((j+parity)%2,) for j, u in enumerate(port_list))
    entry, frame, word = idx[8, 0, tour][0]
    assert frame == identity
    example[entry] = word
assert example == {957: (2,), 969: (8, 11, 6, 2)}

rng = Random(20261215)
# Before gluing, vertices are named by occurrence numbers. Each has a list
# of its rays in the surface orientation. A mark is the index of the ray
# immediately before the marked sector. A bare ray will get a mate later.
colors, rotations, marked, alias = {}, {}, {}, {}
internal = []
disks, ports, anchors, mate = [], {}, {}, {}
pending = defaultdict(list)
counts = Counter()

def new_site(x):
    v = len(colors)
    colors[v] = x
    alias[v] = v
    return v

def node(kind):
    disks.append((kind, []))
    return disks[-1][1]

def port(disk, v, name, bit, rays, gap_mark=0):
    w = len(ports)
    disk.append(w)
    rec = name, colors[v], bit, tuple(rays), gap_mark
    ports[w] = v, rec, id(disk)
    return w

def connect(w, z):
    assert w != z and w not in mate and z not in mate
    v, (t, x, bit, rays, _), a = ports[w]
    u, (s, y, alt, other, _), b = ports[z]
    mate[w], mate[z] = z, w
    counts['links'] += 1
    if a == b:
        counts['loops ' + t + s] += 1
    if t == 'd':
        assert s == 'd' and x == y and bit != alt
        assert set(rays + other) == nbr[x]
        assert alias[u] == u and alias[v] == v
        alias[u] = v
        rotations[v] += rotations.pop(u)
        marked[v] = 1 if bit else 3
    elif t in 'bs':
        assert s in 'bs' and x in nbr[y]
        for k, l, end in ((v,u,w),(u,v,z)):
            pos = anchors[end]
            assert rotations[k][pos] is None
            rotations[k][pos] = l
    else:
        assert t == 'l' and s == 't' and v == u and rays == other

def bare(disk, v, pos, y, shoulder=()):
    t = 's' if shoulder else 'b'
    w = port(disk, v, t, int(t == 's' and marked[v] == 2),
             shoulder or (y,), int(marked[v] == pos and t == 'b'))
    anchors[w] = pos
    pending['bare', colors[v], y].append(w)
    return w

def add_disk(kind, sites, faces, flags, flip):
    vertices = [new_site(x) for x in sites]
    # Derive the original rotations by going round polygon interiors,
    # including the filled square of a four-triangle ring.
    turns = {v:{} for v in vertices}
    for face in faces:
        q = [vertices[i] for i in face][::(-1 if flip else 1)]
        internal.append(q)
        for i, v in enumerate(q):
            turns[v][q[(i+1) % len(q)]] = q[i-1]
    for v, locally in turns.items():
        r, = set(locally) - set(locally.values())
        ray = [r]
        while ray[-1] in locally:
            ray.append(locally[ray[-1]])
        assert len(ray) == len(locally) + 1 and 2 <= len(ray) <= 4
        assert len({colors[z] for z in ray}) == len(ray)
        rotations[v] = ray
        if len(ray) == 4:
            marked[v] = 3
    d = node(kind)
    v = next(x for x in vertices if len(rotations[x]) < 4)
    first = v
    bank = kind >= 8
    while True:
        ray = rotations[v]
        labs = tuple(colors[z] for z in ray)
        missing = sorted(nbr[colors[v]] - set(labs))
        name, bit = flags[vertices.index(v)] if missing else ('',0)
        if len(ray) == 3:
            assert name == 's'
            marked[v] = 2 if bit else 3
            bare(d, v, 3, missing[0], labs)
            ray.append(None)
        elif len(ray) == 2:
            w = port(d, v, name, bit, labs)
            anchors[w] = ray[0]
            if name == 'l':
                # Replace an original triangular pair by a single port.
                # Keep its two rays in their actual rotation order.
                at = node(0)
                rng.shuffle(missing)
                marked[v] = rng.choice((1,2,3))
                ray.extend([None,None])
                z = port(at, v, 't', 0, labs, marked[v] == 1)
                anchors[z] = ray[1]
                connect(w, z)
                for i, y in enumerate(missing,2):
                    bare(at, v, i, y)
            else:
                pending['d',colors[v],frozenset(labs),bit].append(w)
        if bank and missing and 2 <= vertices.index(ray[0]) < kind:
            w = d[-1]
            a, rec, b = ports[w]
            ports[w] = a, rec[:-1] + (1,), b
        v = ray[0]
        if v == first:
            break

def strip(m, p, flip, decoration):
    sites = [p[0], p[2], p[4]]
    for _ in range(m-1):
        sites.append(sites[-3]^1)
    faces = [(i,i+1,i+2)[::(-1 if i%2 else 1)] for i in range(m)]
    flags = dict(zip((0,1,m,m+1) if m>1 else (0,1,2), decoration))
    add_disk(m, sites, faces, flags, flip)

def rim(n, p, flip, decoration):
    labels = (0,2,4,5,1,3) if n==3 else (0,2,1,3,4,5,4,5)
    sites = [p[x] for x in labels]
    faces = [tuple(range(n))] + [((i+1)%n,i,i+n) for i in range(n)]
    flags = dict(zip(range(n,2*n), decoration))
    add_disk(2-n, sites, faces, flags, flip)

def generate():
    for x in labels:
        for order in permutations(sorted(nbr[x])):
            v = new_site(x)
            rotations[v] = [None]*4
            marked[v] = rng.randrange(4)
            d = node(0)
            for j,y in enumerate(order):
                bare(d,v,j,y)
    # All decorations and both orientations of every base template.
    # The 24 axis permutations with even sign parity balance every
    # directed bare request. Complementary d flags and opposite tips
    # then give equal counts of the two ends of a split link.
    subgroup = [p for p in group if (p[0]+p[2]+p[4])%2 == 0]
    tip = (('l',0),('d',0),('d',1))
    shoulder = (('s',0),('s',1))
    for m in [*range(1,10), -1, -2, *range(10,21), 59, 106, 137]:
        for flip in (0,1):
            if m<=1:
                decorations = choices(tip,repeat=4 if m==-2 else 3)
            elif m<=9:
                decorations = choices(tip,shoulder,shoulder,tip)
            else:
                decorations = [(tip[1+i],shoulder[i],shoulder[flip],tip[2-i]) for i in (0,1)]
            for pattern in decorations:
                for p in subgroup:
                    if m > 0:
                        strip(m, p, flip, pattern)
                    else:
                        rim(2-m, p, flip, pattern)
    # Prefer loops whenever a bare pair or a pair of split tips permits one.
    for key, starts in pending.items():
        if not starts:
            continue
        if key[0] == 'bare':
            _,x,y = key
            ends = pending['bare',y,x]
        else:
            _,x,r,b = key
            ends = pending['d',x,frozenset(nbr[x]-r),1-b]
        assert len(starts) == len(ends)
        by_node = {ports[z][2]:z for z in ends}
        for w in starts:
            z = by_node.pop(ports[w][2],None)
            if z is not None:
                connect(w,z)
        rest = [z for z in ends if z not in mate]
        rng.shuffle(rest)
        for w in starts:
            if w not in mate:
                connect(w,rest.pop())
        assert not rest
        starts.clear()
        ends.clear()
    assert len(ports) == len(mate)

def anchor(w):
    # A point on a surviving face specified by the very next original dart.
    v, (t, *_), _ = ports[w]
    if t in 'bs':
        return rotations[v][anchors[w]], v
    if t == 't':
        return alias[anchors[w]], alias[v]
    return alias[v], alias[anchors[w]]

def direct(dart):
    u, v = dart
    r = rotations[v]
    k = r.index(u)
    return colors[v] + 6 * (marked[v] == k), (v,r[(k+1)%4])

def test():
    generate()
    for v,r in rotations.items():
        assert len(r) == 4 and alias[v] == v
        r[:] = [alias[u] for u in r]
        assert {colors[u] for u in r} == nbr[colors[v]]
    assert all(v in rotations[u] for v,r in rotations.items() for u in r)
    # Record internally consumed darts using just the input tile polygons.
    used = set()
    for q in internal:
        r = [alias[x] for x in q]
        for i,v in enumerate(r):
            dart = (r[(i+1)%len(r)], v)
            x, following = direct(dart)
            assert x < 6 and following == (v,r[i-1]) and dart not in used
            used.add(dart)
    counts['internal faces'] = len(internal)
    counts['internal darts'] = len(used)
    observed, exits, nxt, orientation, types = {}, {}, {}, {}, {}
    for m, d in disks:
        k = 8 + m % 2 if m >= 8 else m
        n, phase = divmod((m-k)//2, 3)
        key = k, phase, tuple(ports[w][1] for w in d)
        trace = idx[key]
        for j, (i,p,word) in enumerate(trace):
            w = d[j]
            a = d[(j+1)%len(d)]
            nxt[w] = mate[a]
            types[w] = i
            o = rows[i][-1]
            exits[w] = group[o[phase % len(o)][0]]
            orientation[w] = p
            if n and len(o)==3:
                h = max(i+1 for i,x in enumerate(word) if x>=6)
                assert all(x>=6 for x in word[h-3:h])
                word = word[:h] + word[h-3:h]*n + word[h:]
            observed[w] = word
            counts['empty words'] += not word
            assert product(p,exits[w]) == trace[(j+1)%len(d)][1]
    assert sorted(nxt.values()) == list(range(len(ports)))
    seen = set()
    for w in range(len(ports)):
        if w in seen:
            continue
        dart = anchor(w)
        x, f = w, identity
        nodes = set()
        repeated = False
        letters = 0
        while x not in seen:
            seen.add(x)
            disk = ports[x][2]
            repeated |= disk in nodes
            nodes.add(disk)
            assert dart == anchor(x)
            assert product(orientation[w],f) == orientation[x]
            for a in observed[x]:
                assert dart not in used
                used.add(dart)
                b, dart = direct(dart)
                assert a == b
                letters += 1
                counts['marks'] += a>=6
            y = nxt[x]
            g = rel(orientation[mate[y]],orientation[y])
            f = product(product(f, exits[x]),g)
            x = y
        assert letters > 0 and x == w and dart == anchor(w) and f == identity
        counts['surviving faces'] += 1
        counts['repeated disk faces'] += repeated
        counts['surviving darts'] += letters
    print("Agreed on",len(used),"original darts.")
    assert len(used) == 4*len(rotations)
    assert counts['marks'] == len(rotations)
    assert len(set(types.values())) == len(rows)
    assert counts['loops dd'] and counts['loops ss'] and counts['repeated disk faces']
    print(len(disks), "disks,", len(rotations), "original sites,", len(seen), "port occurrences")
    print(len(set(types.values())), "distinct rooted types used")
    for key in sorted(counts):
        print(key, counts[key])
    print("All original darts accounted for. All traces agree.")

if __name__ == '__main__':
    test()
