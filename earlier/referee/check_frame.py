"""Reproduce the five-corner negative control from math.md using Python 3.9+."""
from hashlib import sha256
from itertools import accumulate, permutations
from pathlib import Path
import lzma
import sys

PROOF = Path(__file__).resolve().parents[1] / "proof"
sys.path.insert(0, str(PROOF))
import catalog

if not __debug__ or sys.byteorder != "little":
    raise SystemExit("Enable assertions and use a little-endian machine.")

rows = list(catalog.catalog())
labels = range(6)
group = [p for p in permutations(labels) if all(p[x ^ 1] == p[x] ^ 1 for x in labels)]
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


# Reconstruct the lexicographic link indices independently of the C++ reader.
partners = {}
starts = [0]
for _, _, _, port, _ in rows:
    if port not in partners:
        partners[port] = [(j, g) for j, row in enumerate(rows)
                          for g, p in enumerate(group) if fits(port, row[3], p)]
    starts.append(starts[-1] + len(partners[port]))
assert starts[-1] == 841392


def link(i, j, g):
    return starts[i] + partners[rows[i][3]].index((j, g))


table = memoryview(lzma.decompress((PROOF / "charges.xz").read_bytes()))
assert sha256(table).hexdigest() == "ca00421f44f8b90134745d67b4364037afa7238e606ab1accca0130aa2740e4f"
offset = 0


def read(n, code="i"):
    global offset
    width = {"i": 4, "H": 2}[code]
    end = offset + width * n
    values = table[offset:end].cast(code)
    offset = end
    assert len(values) == n
    return values


magic, D, tokens = read(3)
assert magic == 0x50434331
states = read(len(rows), "H")
state, fee = read(starts[-1], "H"), read(starts[-1])
angles = list(accumulate((states[i] * states[r[2]] for i, r in enumerate(rows)), initial=0))
outgoing, incoming, theta = read(angles[-1], "H"), read(angles[-1], "H"), read(angles[-1])
bank_prices = [read(1180258) for _ in range(5)]
first, size = read(tokens, "H"), read(tokens, "H")
begin = list(accumulate(size, initial=0))
entries = read(begin[-1])


def side(a, b):
    assert first[a] <= b < first[a] + size[a]
    return entries[begin[a] + b - first[a]]


# Each corner starts at rooted type i and ends at j. The next link returns to i.
i = 147
kind, degree, j, start_port, ((exit_id, word),) = rows[i]
assert (kind, degree, j, exit_id, word) == (1, 3, 139, 20, (2,))
assert start_port[0] == rows[j][3][0] == "d"
changes = [3, 7, 7, 3, 3]
assert all(all(group[g][group[g][x]] == x for x in labels) for g in changes)
forward = [link(j, i, g) for g in changes]
backward = [link(i, j, g) for g in changes]
h = [angles[i] + state[backward[r - 1]] * states[j] + state[e] for r, e in enumerate(forward)]
assert forward == [61560, 61561, 61561, 61560, 61560]
assert h == [561470, 561471, 561538, 561537, 561470]
frame = group[0]
letters, costs = [], []
for a, b, e, g in zip(h, h[1:] + h[:1], forward, changes):
    letters.append(frame[word[0]])
    costs.append(theta[a] + fee[e] + side(outgoing[a], incoming[b]))
    frame = tuple(frame[group[exit_id][group[g][x]]] for x in labels)
assert letters == [2, 5, 3, 4, 0]
assert len(set(letters)) == 5
assert all(x in neighbors[letters[r - 1]] for r, x in enumerate(letters))
assert sum(costs) == 3046342908 < 2 * D
assert frame == (0, 1, 3, 2, 5, 4) and frame != group[0]
if __name__ == "__main__":
    print("Unmarked labels", letters)
    print("Step costs", costs)
    print("Total", sum(costs), "<", 2 * D)
    print("Final frame", frame, "fails identity closure")
