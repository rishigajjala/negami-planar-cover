"""Derive the port data from oriented polygon incidences, not strip tours.

The only input from colors/ is catalog.txt as produced by the executable
catalog generator, used for the final comparison.
"""
from itertools import permutations, product
from functools import lru_cache
from pathlib import Path
from collections import Counter

group = []
for axis in permutations(range(3)):
    for flips in product([0,1], repeat=3):
        group.append(tuple(2*axis[x//2]+(flips[x//2]^(x%2)) for x in range(6)))
group.sort()

def molded(m, handedness):
    """Trace the exposed noninterior edges using directed face corners."""
    if m>0:
        labels = [4,3,1]
        for _ in range(m-1):
            labels.append(labels[-3]^1)
        polygons = [(i, i+1, i+2) if i%2 else (i, i+2, i+1) for i in range(m)]
        root = 0
    else:
        # First a central polygon, then one triangle per side.
        t = 3 if m==-1 else 4
        labels = [0,2,4,5,1,3] if t==3 else [0,2,1,3,4,5,4,5]
        polygons = [tuple(range(t))]
        polygons.extend(((i+1)%t, i, t+i) for i in range(t))
        root = t
    turns = [{} for _ in labels]
    for poly in polygons:
        boundary = poly if handedness else poly[::-1]
        for i,v in enumerate(boundary):
            y,x = boundary[i-1],boundary[(i+1)%len(boundary)]
            assert labels[v]//2 != labels[x]//2 and x not in turns[v]
            turns[v][x] = y
    exposed = {}
    for v,successor in enumerate(turns):
        first, = set(successor)-set(successor.values())
        seq = [first]
        while seq[-1] in successor:
            seq.append(successor[seq[-1]])
        assert len(seq)==len(successor)+1
        assert len(seq)==len(set(labels[i] for i in seq))
        exposed[v] = seq
    tour=[]
    v=root
    while not tour or v!=root:
        tour.append(v)
        v=exposed[v][0]
        assert len(tour)<=len(labels)
    assert set(tour)==set(range(len(labels)))
    result=[]
    for v in tour:
        rays = tuple(labels[i] for i in exposed[v])
        if len(rays)<4:
            result.append([labels[v],rays,[]])
        else:
            result[-1][2].append((labels[v],1))
    return tuple((label,rays,tuple(gap)) for label,rays,gap in result)

def flags(p):
    return (('s',0), ('s',1)) if len(p[1])==3 else (('d',1), ('l',0), ('d',0))

def ordinary():
    # Use an unrelated original label and all cyclic orders modulo rotation.
    for tail in permutations([1,4,5]):
        rays=(0,)+tail
        for mark in range(4):
            for triangular in range(-1,4):
                if triangular==mark: continue
                if triangular>=0 and rays[triangular]//2==rays[(triangular+1)%4]//2: continue
                pairs=[]
                for j in range(4):
                    if triangular>=0 and (j-1)%4==triangular: continue
                    a=(rays[j],)
                    k=j
                    if j==triangular:
                        k=(k+1)%4
                        a+=(rays[k],)
                    pairs.append((('t' if len(a)==2 else 'b',2,0,a),((2,int(k==mark)),)))
                yield tuple(pairs)

@lru_cache(None)
def minimizing(seq):
    candidates=[tuple(p[x] for x in seq) for p in group]
    best=min(candidates)
    assert candidates.count(best)==1
    return group[candidates.index(best)]

def rooted(d, i):
    r=d[i:]+d[:i]
    seq=tuple(w for ((_,x,_,rays),gap) in r for w in (x,*rays,*(z for z,_ in gap)))
    p=minimizing(seq)
    key=tuple(((k,p[x],bit,tuple(p[w] for w in rays)), tuple((p[z],b) for z,b in gap))
              for ((k,x,bit,rays),gap) in r)
    return key,p

def read_message(key):
    (type1,x,bit1,_),gap = key[0]
    type2,y,bit2,_ = key[1][0]
    word=[]
    if type1=='s': word.append(x+(0 if bit1 else 6))
    for z,b in gap: word.append(z+6*b)
    if type2 in ('d','s'): word.append(y+6*bit2)
    return tuple(word)

records={}
long_tests=0
physical=0
def insert(kind, variants):
    global long_tests, physical
    physical+=len(variants)
    rooted_variants=[[rooted(d,j) for j in range(len(d))] for d in variants]
    for i in range(len(variants[0])):
        base = rooted_variants[0][i][0]
        dest = rooted_variants[0][(i+1)%len(base)][0]
        long=kind>=8 and bool(base[0][1])
        words=[]
        for phase,roots in enumerate(rooted_variants):
            k,p = roots[i]
            nxt,h = roots[(i+1)%len(base)]
            assert base[0][0]==k[0][0] and dest[0][0]==nxt[0][0]
            g=group.index(tuple(p[h.index(x)] for x in range(6)))
            word=read_message(k)
            if phase<(3 if long else 1): words.append((g,word))
            else:
                g0,word0=words[phase%len(words)]
                assert g==g0
                if not long: assert word==word0
                else:
                    marks=[x for x in word0 if x>=6]
                    assert len(marks)>=3
                    assert len(set(x//2 for x in marks[-3:]))==3
                    assert [x for x in word if x>=6]==marks+marks[-3:]*(phase//3)
                    assert [x for x in word if x<6]==[x for x in word0 if x<6]
                    long_tests+=1
        value=(len(base),dest,base[0][0],tuple(words))
        assert records.setdefault((kind,base),value)==value
for d in ordinary():
    insert(0,[d])
for kind in [-1,-2,*range(1,10)]:
    for hand in (0,1):
        variants=[molded(kind+2*r,hand) for r in range(31 if kind>=8 else 1)]
        for bits in product(*map(flags,variants[0])):
            family=[tuple(((t,x,b,rays),gap) for (x,rays,gap),(t,b) in zip(poly,bits))
                    for poly in variants]
            insert(kind,family)
keys=sorted(records)
id_of={k:i for i,k in enumerate(keys)}
rows=Path('catalog.txt').read_text().splitlines()
assert int(rows[0])==len(keys)==len(rows)-1
for i,(kind,d) in enumerate(keys):
    deg,dest,(t,x,b,rays),messages=records[kind,d]
    encoded=[kind,deg,id_of[kind,dest],t,x,b,len(rays),*rays,len(messages)]
    for g,word in messages:
        encoded.extend([g,len(word),*word])
    assert rows[i+1].split()==list(map(str,encoded)),(i,rows[i+1],encoded)
print("Physical variants checked",physical)
print("Nontrivial period comparisons",long_tests)
print("Roots by kind",dict(sorted(Counter(k for k,_ in keys).items())))
print("All",len(keys),"serialized rows agree exactly.")
