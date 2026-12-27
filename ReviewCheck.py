"""Adversarial checks for the review. Pure Python, no vote solver or grid imports."""
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache


def longest(rows):
    """Maximum chain, with distinct IDs for duplicate ballots."""
    best = 0
    for anchor in rows:
        diffs = [frozenset(i for i, (u, v) in enumerate(zip(anchor, row)) if u != v)
                 for row in rows]
        diffs.sort(key=len)
        lengths = []
        for i, x in enumerate(diffs):
            lengths.append(1 + max((lengths[j] for j in range(i) if diffs[j] <= x), default=0))
        best = max(best, max(lengths))
    return best


def aligned(rows):
    return all(sum(x != y for x, y in zip(col, col[1:])) <= 1 for col in zip(*rows))


def check_core():
    count = 0
    for n in range(6):
        for rows in combinations_with_replacement(list(product(range(2), repeat=3)), n):
            brute = next(m for m in range(n, -1, -1)
                         if any(aligned(order) for order in permutations(rows, m)))
            if longest(rows) != brute:
                raise AssertionError(rows)
            count += 1
    print(f"Core size matches exhaustive orders on {count} multisets.")


def check_gadget():
    # n=k=2. Enumerate *every* gate-passing panel, not just the forward encoding.
    n, k, m, ranks = 2, 2, 18, 6
    extras = range(m, m+ranks+1)
    columns = [(i, a) for i in range(ranks) for a in range(m+1)]
    masks = {(i, a): sum(1 << w for w in range(m+ranks+1)
                         if (w < a if w < m else w-m < ranks-i))
             for i, a in columns}
    gate = sum(1 << w for w in extras)

    def clauses(edge):
        # True values of all three disjuncts are evaluated from majority columns.
        yield [(None, True)]
        for i in range(k):
            yield [((i, n), True)]
        for i, j, a in product(range(k), range(k), range(m)):
            r = k + i + k*j
            u, v = max(0, a-n) % n, max(0, a-n)//n % n
            for consequent in [((i, u), False), ((i, u+1), True),
                               ((j, v), False), ((j, v+1), True),
                               (None, i >= j or (u != v and edge))]:
                yield [((r, a), True), ((r, a+1), False), consequent]

    formulas = [list(clauses(edge)) for edge in [False, True]]
    wins = [0, 0]
    canonical = (0, 1, 2, 7, 12, 17)
    count = 0
    for ids in combinations(range(m), ranks):
        mask = gate | sum(1 << i for i in ids)
        w = {p: bin(v & mask).count("1") > ranks for p, v in masks.items()}
        w[None] = bin(gate & mask).count("1") > ranks
        for edge, q in enumerate(formulas):
            result = all(any(w[p] == sign for p, sign in clause) for clause in q)
            if result and (not edge or ids[:2] != (0, 1)):
                raise AssertionError((ids, edge))
            if ids == canonical and result != bool(edge):
                raise AssertionError("canonical witness")
            wins[edge] += result
            count += 1
    if not wins[1]:
        raise AssertionError("no witness")
    print(f"Three-literal gadget checked on {count} panel/graph pairs. Winners {wins}.")


@lru_cache(None)
def layer(n, d):
    # Independent weighted-CNF route. Variable bit for each (axis,level,label).
    base = next(b for b in range(1, n+2) if b**d > n)
    pin = {}
    groups = []
    for i, j in product(range(d), range(d+1)):
        group = []
        for u in range(n//base**j+1):
            pin[i, j, u] = 1 << len(pin)
            group.append(pin[i, j, u])
        groups.append(group)
    exclusions = [x | y for g in groups for x, y in combinations(g, 2)]
    for i, j, x in product(range(d), range(1, d+1), range(n+1)):
        exclusions.extend(pin[i, 0, x] | pin[i, j, u] for u in range(n//base**j+1)
                          if u != x//base**j)
    legal = {}
    for subset in combinations(pin.values(), d*(d+1)):
        mask = sum(subset)
        if not any(mask & e == e for e in exclusions):
            point = tuple(next(x for x in range(n+1) if pin[i, 0, x] & mask)
                          for i in range(d))
            legal[mask] = point
    if len(legal) != (n+1)**d or len(set(legal.values())) != len(legal):
        raise AssertionError("pin consistency")
    return base, pin, legal


def check_sat():
    count = 0
    for d, n in [(1, 0), (1, 5), (2, 2), (3, 1)]:
        base, pin, legal = layer(n, d)
        pool = list(product(combinations_with_replacement(range(n+1), 2), repeat=d))
        for length in range(3):
            for boxes in combinations_with_replacement(pool, length):
                exclusions = []
                for box in boxes:
                    factors = []
                    for i, (lo, hi) in enumerate(box):
                        labels = set()
                        for x in range(lo, hi+1):
                            # Ascend directly from a point, using clipped endpoints.
                            j = max(t for t in range(d+1) if lo <= x//base**t*base**t
                                    and min(n, (x//base**t+1)*base**t-1) <= hi)
                            labels.add(pin[i, j, x//base**j])
                        factors.append(labels)
                    exclusions.extend(sum(p) for p in product(*factors))
                for mask, point in legal.items():
                    hit = any(all(lo <= x <= hi for (lo, hi), x in zip(p, point)) for p in boxes)
                    if hit != any(mask & e == e for e in exclusions):
                        raise AssertionError((boxes, point))
                    count += 1
    print(f"Weighted-CNF route checked on {count} point/family pairs.")


if __name__ == "__main__":
    check_core()
    check_gadget()
    check_sat()
