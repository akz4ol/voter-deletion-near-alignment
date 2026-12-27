"""Independent finite binary CSP construction and regression checks for Grid.lean.

All input intervals are inclusive. A wrong-dimensional box is an error.
Use only the standard library. The test oracle enumerates points separately.
"""
from itertools import combinations, combinations_with_replacement, product
from random import Random


def compress(limit, d, boxes):
    """Return one common representative set for all axes and index boxes."""
    if d < 1 or limit < 0 or any(len(p) != d for p in boxes):
        raise ValueError("expected positive dimension and nonempty grid")
    cuts = {0, limit + 1}
    clipped = []
    for p in boxes:
        box = [(max(a, 0), min(b, limit)) for a, b in p]
        if any(a > b for a, b in box):
            continue
        clipped.append(box)
        for a, b in box:
            cuts.update([a, b + 1])
    values = sorted(cuts)
    rank = {a: i for i, a in enumerate(values)}
    return values[:-1], [tuple((rank[a], rank[b+1]-1) for a, b in p)
                         for p in clipped]


def cells(n, d, base, interval):
    """List (level, label) pairs for maximal aligned cells in an interval."""
    lo, hi = interval

    def full(j, label):
        size = base**j
        return lo <= label * size and min(n, (label+1)*size-1) <= hi

    out = []
    for j in range(d+1):
        level = [(j, u) for u in range(n // base**j + 1)
                 if full(j, u) and (j == d or not full(j+1, u // base))]
        if len(level) > 2*base:
            raise AssertionError("cell bound")
        out.extend(level)
    return out


def binary(limit, d, boxes):
    """Materialize coordinate domains and certificate-to-coordinate relations.

    Each entry in a table domain is a tuple of allowed sets, one set for
    each binary link. Empty tables can be satisfied by the dummy certificate.
    """
    reps, boxes = compress(limit, d, boxes)
    n = len(reps) - 1
    base = next(i for i in range(1, n+2) if i**d > n)
    if (2*base)**d > 4**d*(n+1):
        raise AssertionError("radix bound")
    tables = {level: set() for level in product(range(d+1), repeat=d)}
    for box in boxes:
        for record in product(*(cells(n, d, base, axis) for axis in box)):
            levels, row = zip(*record)
            tables[levels].add(row)
    domains = {}
    all_ids = frozenset(range(n+1))
    for levels, rows in tables.items():
        if not rows:
            domains[levels] = [(all_ids,)*d]
            continue
        if len(rows) > len(boxes)*(2*base)**d:
            raise AssertionError("table bound")
        # Prefixes suffice among the subsets permitted in Boxes.Legal.
        domains[levels] = []
        for i in range(d):
            used = {row[:i+1] for row in rows}
            for prefix in {row[:i] for row in rows}:
                for label in range(n // base**levels[i] + 1):
                    path = prefix + (label,)
                    if path not in used:
                        links = tuple(frozenset(z for z in all_ids
                                                if z // base**levels[j] == u)
                                      for j, u in enumerate(path))
                        domains[levels].append(links + (all_ids,)*(d-i-1))
    return reps, domains


def check(limit, d, boxes):
    reps, domains = binary(limit, d, boxes)

    def expected(point):
        return not any(all(a <= x <= b for x, (a, b) in zip(point, p)) for p in boxes)

    def accepted(indices):
        return all(any(all(x in allowed for x, allowed in zip(indices, row))
                       for row in part) for part in domains.values())

    # Compare every grid point, including points omitted by compression.
    count = 0
    for point in product(range(limit+1), repeat=d):
        ids = tuple(max(i for i, a in enumerate(reps) if a <= x) for x in point)
        if expected(point) != accepted(ids):
            raise AssertionError((point, boxes, domains))
        count += 1
    return count


if __name__ == "__main__":
    rng = Random(731)
    cases = points = 0
    for d, n in [(1, 4), (2, 2)]:
        pool = list(product(combinations_with_replacement(range(n+1), 2), repeat=d))
        for m in range(3):
            for family in combinations_with_replacement(pool, m):
                points += check(n, d, family)
                cases += 1
    for d in [1, 2, 3, 4]:
        for trial in range(20):
            n = trial % 4
            boxes = [[tuple(sorted((rng.randint(-1, n+1), rng.randint(-1, n+1))))
                      for _ in range(d)] for _ in range(trial % 7)]
            points += check(n, d, boxes)
            cases += 1
    # Two covering intervals separated by one point on a huge grid.
    top = 2**256
    reps, parts = binary(top, 1, [[(0, top-3)], [(top-1, top)]])
    free = [x for i, x in enumerate(reps)
            if all(any(i in links[0] for links in part) for part in parts.values())]
    if free != [top-2]:
        raise AssertionError(free)
    print(f"Passed {points} point comparisons in {cases} grid instances and a 257-bit endpoint check.")
