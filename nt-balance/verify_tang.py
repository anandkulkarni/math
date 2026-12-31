"""Check the sharp example for the hypercube test for ultra NT-balance.

The graph was published by Luke Michael Ayre (LuminaBench, 2 Dec 2026).
The edge rule below uses the two-layer coordinates in NTBalance.tex.

Run with Python 3. No dependencies, input, network or symmetry reduction.
Vertex labels 0..11 mean A_0..A_11 and 12..23 mean B_0..B_11.
"""
from collections import Counter, deque
from itertools import combinations


def check(condition, label):
    if not condition:
        raise ValueError(label)


def graph():
    adj = [set() for _ in range(24)]

    def edge(u, v):
        check(u != v and v not in adj[u], "Loop or duplicate edge")
        adj[u].add(v)
        adj[v].add(u)

    for i in range(12):
        for start in (0, 12):
            edge(start + i, start + (i + 4) % 12)
        for shift in (0, 1, 4):
            edge(i, 12 + (i + shift) % 12)
    return adj


def check_relabeling(adj):
    # (i,b) represents r^i s^b. Check the full Cayley neighbor set at each x.
    generators = [(4, 0), (8, 0), (2, 1), (7, 1), (10, 1)]
    label = [((5 * i + 2 * b) % 12, b) for b in range(2) for i in range(12)]
    check(len(set(label)) == 24, "Labels must be distinct")
    for x, (i, b) in enumerate(label):
        expected = {((i + (-1)**b * j) % 12, b ^ c) for j, c in generators}
        check({label[y] for y in adj[x]} == expected, ("Cayley edges", x))


def distances(adj, source):
    d = [-1] * len(adj)
    d[source] = 0
    queue = deque([source])
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if d[v] == -1:
                d[v] = d[u] + 1
                queue.append(v)
    check(min(d) == 0, "Disconnected graph")
    return d


def n(d, u, v, a):
    # Tang's strict threshold, with x running over ALL vertices.
    return sum(row[u] < a + row[v] for row in d)


def compare(d, u, v, a):
    return n(d, u, v, a), n(d, v, u, a)


def main():
    adj = graph()
    check_relabeling(adj)
    check(all(len(row) == 5 for row in adj), "Wrong degree")
    d = [distances(adj, u) for u in range(len(adj))]
    diameter = max(map(max, d))
    check(diameter == 4, "Wrong diameter")
    print("24 vertices, 60 edges, diameter 4")
    print("From A0 to A:", *d[0][:12])
    print("From A0 to B:", *d[0][12:])

    pairs = list(combinations(range(len(adj)), 2))
    failures = []
    for u, v in pairs:
        left, right = compare(d, u, v, 0)
        check(left == right, ("NT imbalance", u, v, left, right))
        if any(n(d, u, v, a) != n(d, v, u, a)
               for a in range(-diameter, diameter + 1)):
            failures.append((u, v))
    # For thresholds outside this interval both counts are 0 or both are 24.
    print("NT-balanced pairs:", len(pairs))
    print("Pairs violating ultra NT-balance:", len(failures))
    check(len(pairs) == 276 and len(failures) == 48, "Pair counts")
    check(compare(d, 0, 2, 0) == (10, 10), "Wrong ordinary counts")
    check(compare(d, 0, 2, -1) == (7, 6), "Wrong shifted counts")
    print("A0 vs A2 at a = 0 and -1:", compare(d, 0, 2, 0), compare(d, 0, 2, -1))
    check(compare(d, 0, 2, 2) == (18, 17), "Complementary threshold")
    print("k | multiplicities of d(x,A0) - d(x,Ak), in order -4 to 4")
    for k in range(1, 7):
        freq = Counter(row[0] - row[k] for row in d)
        print(k, "|", *(freq[j] for j in range(-4, 5)))

    # Construct the Cartesian product directly, then recompute its distances.
    prism = [{24 * b + v for v in adj[u]} | {24 * (1 - b) + u}
             for b in range(2) for u in range(24)]
    p = [distances(prism, u) for u in range(48)]
    result = compare(p, 0, 26, 0)
    check(result == (21, 20), "Wrong product counts")
    print("G x K2, (A0,0) vs (A2,1):", result)


if __name__ == "__main__":
    main()
