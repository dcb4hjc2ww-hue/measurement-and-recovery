"""Check the 1,422 witnesses without using the search or move generator."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import csv

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")

HERE = Path(__file__).resolve().parent
VERTICES = range(128)
STEPS = [1 << d for d in range(7)]
EDGES = [(x, x | b) for b in STEPS for x in VERTICES if not x & b]


def graph(code):
    assert len(code) == 112 and all(c in "0123456789abcdef" for c in code)
    bits = f"{int(code, 16):0448b}"
    assert bits.count("1") == 304
    adj = [set() for _ in VERTICES]
    for bit, (x, y) in zip(bits, EDGES, strict=True):
        if bit == "1":
            adj[x].add(y)
            adj[y].add(x)
    # A pair with two different common neighbors would close a square.
    seen = set()
    for neighbors in adj:
        for pair in combinations(sorted(neighbors), 2):
            assert pair not in seen
            seen.add(pair)
    return adj


def returns(adj, start):
    # Split a closed walk of length eight into two four-step walks
    # from start to the same midpoint, reversing the second half.
    counts = {start: 1}
    for _ in range(4):
        nxt = defaultdict(int)
        for x, count in counts.items():
            for y in adj[x]:
                nxt[y] += count
        counts = nxt
    return sum(c * c for c in counts.values())


def check_previous(graphs, previous):
    with previous.open() as f:
        old = list(csv.DictReader(f))
    with (HERE / "data/previous.csv").open() as f:
        maps = list(csv.DictReader(f))
    assert len(maps) == len(old) == 1416
    used = set()
    for row, (g, m) in enumerate(zip(old, maps, strict=True), 1):
        k = int(m["local_row"])
        assert int(m["previous_row"]) == row and k in graphs and k not in used
        used.add(k)
        p, flip = m["axis_permutation"], int(m["flip_mask"])
        assert sorted(p) == list("0123456") and flip in VERTICES
        f = [flip ^ sum(1 << int(p[i]) for i in range(7) if x & (1 << i))
             for x in VERTICES]
        for x, neighbors in enumerate(graph(g["canonical"])):
            assert {f[y] for y in neighbors} == graphs[k][f[x]]
    added = sorted(set(graphs) - used)
    assert added == [1224, 1228, 1328, 1329, 1330, 1403]
    print("Previous representatives matched by cube symmetries", len(used))
    print("Six additional rows", added)


if __name__ == "__main__":
    lines = (HERE / "data/Q7.txt").read_text().splitlines()
    assert len(lines) == 1422
    graphs = {}
    profiles = set()
    for k, line in enumerate(lines, 1):
        g = graphs[k] = graph(line)
        assert Counter(map(len, g)) == {4: 32, 5: 96}
        profile = tuple(sorted(returns(g, x) for x in VERTICES))
        assert profile not in profiles, k
        profiles.add(profile)
    print("Square-free graphs with 304 edges and distinct eight-step profiles", len(profiles))
    check_previous(graphs, HERE.parent / "master.csv")
