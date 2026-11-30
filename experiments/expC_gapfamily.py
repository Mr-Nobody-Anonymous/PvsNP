#!/usr/bin/env python3
"""
Experiment C — ROUTE 2 push: construct a chain-rule gap family from
range-avoidance, in the formula universe (the IV.1 recipe, toy scale).

Model (sharing = the wire-clustering prototype):
  universe   : 4-var truth tables (16-bit words)
  basis      : 6 free leaves (0, 1, and 4 variable tables)
  DL(v)      : min NAND-formula size for v over the basis
  DL(y | S)  : min size for y over basis + extra leaves S   (conditioning)
  DL_sh(x,y) : min over witness trees t of x of  [size(t) + DL(y | nodes(t))]
               -- 'joint' cost with full subformula sharing
  G(x,y)     : DL(x) + DL(y | {x}) - DL_sh(x,y)      (gap; chain rule: G = O(log))

Range avoidance (toy): y* outside the range of size<=3 formulas (e.g. 0x1234,
checked exhaustively) -- the P4 stand-in, found here by brute force.

Family under test (IV.1): pairs (x, y*) with x of minimal size s and y* the
avoider; also masks/complements/node-shared controls (Theorems B/C predict
G = O(1) for those).

Honesty notes: queries are size-capped (unconditional <= 4, conditional <= 3)
so G is measured against caps; and the avoider is found by exhaustive search,
i.e. NOT efficiently generable -- that is exactly the P4 wall.
"""
import math, random
from itertools import product

MASK = 0xFFFF

def nand(a, b):
    return MASK - (a & b)

VAR = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00]   # x0..x3
BASIS6 = [0, MASK] + VAR

def build(basis, maxsize):
    """best[v] = (size, tree); tree = ('L', i) or ('N', t1, t2); node tables in tree."""
    best = {v: (0, ('L', i)) for i, v in enumerate(basis)}
    levels = [{v for v in basis}]
    for s in range(1, maxsize + 1):
        cur = {}
        for s1 in range(s):
            s2 = s - 1 - s1
            if s1 > s2:      # order to avoid double work (nand not commutative though)
                pass
            for a in levels[s1]:
                for b in levels[s2]:
                    v = nand(a, b)
                    if v not in best:
                        cur[v] = (s, ('N', best[a][1], best[b][1]))
        for v, e in cur.items():
            best[v] = e
        levels.append(set(cur))
        if not cur:
            break
    return best

def nodes_of(tree, table):
    """set of truth tables of all subformulas of tree (needs eval)."""
    def ev(t):
        if t[0] == 'L':
            return table[t[1]]
        return nand(ev(t[1]), ev(t[2]))
    out = set()
    def walk(t):
        out.add(ev(t))
        if t[0] == 'N':
            walk(t[1]); walk(t[2])
    walk(tree)
    return out

def eval_tree(t, basis):
    if t[0] == 'L':
        return basis[t[1]]
    return nand(eval_tree(t[1], basis), eval_tree(t[2], basis))

def minsize_query(basis, maxsize, target):
    if target in basis:
        return 0
    best = {v: 0 for v in basis}
    levels = [{v for v in basis}]
    for s in range(1, maxsize + 1):
        cur = set()
        for s1 in range(s):
            s2 = s - 1 - s1
            for a in levels[s1]:
                for b in levels[s2]:
                    v = nand(a, b)
                    if v not in best:
                        best[v] = s
                        cur.add(v)
                        if v == target:
                            return s
        levels.append(cur)
        if not cur:
            break
    return None   # not found within cap

def main():
    random.seed(20261129)
    print("=== Experiment C : gap families from toy range-avoidance (Route 2) ===")
    b6 = build(BASIS6, 4)
    print(f"basis-6 formulas size<=4: {len(b6)} truth tables covered")

    # avoider: outside size<=3 range (Experiments/Lean already: 0x1234 needs >=4)
    b3 = {v for v in b6 if b6[v][0] <= 3}
    avoiders = [v for v in (0x1234, 0xBEEF, 0x1357, 0x2468, 0x0F1E) if v not in b3]
    print(f"size<=3 range: {len(b3)} tables; avoiders found: {[hex(a) for a in avoiders]}")

    def DL(v):
        return b6[v][0] if v in b6 else None

    def DL_given(v, extra_leaves):
        basis = BASIS6 + list(extra_leaves)
        return minsize_query(basis, 3, v)

    def G(x, y):
        dx = DL(x)
        if dx is None:
            return None
        tree = b6[x][1]
        # recompute tree over BASIS6 for node set
        if eval_tree(tree, BASIS6) != x:
            return None
        nodes = nodes_of(tree, BASIS6)
        dy_x = DL_given(y, [x])
        if dy_x is None:
            return None
        # joint with sharing: size(t) + DL(y | nodes(t)) -- but t itself may not
        # be a min tree for x with fewest nodes; use the min tree we have
        dy_nodes = DL_given(y, sorted(nodes - set(BASIS6)))
        if dy_nodes is None:
            return None
        dl_sh = dx + dy_nodes     # size(t)=dx here
        return dx + dy_x - dl_sh, dx, dy_x, dy_nodes

    # candidate families
    fams = []
    xs = random.sample(sorted(v for v in b6 if b6[v][0] == 3), min(120, sum(1 for v in b6 if b6[v][0] == 3)))
    if len(xs) < 60:
        xs += random.sample(sorted(v for v in b6 if b6[v][0] == 2), min(60, sum(1 for v in b6 if b6[v][0] == 2)))
    for y in avoiders:
        for x in xs:
            fams.append(("avoider", x, y))
            fams.append(("avoider-rev", y, x))
    for x in xs[:60]:
        fams.append(("complement", x, MASK - x))
        fams.append(("mask", x, x ^ 0xAAAA))
        fams.append(("node-share", x, nand(x, 0x0F0F)))
    for _ in range(80):
        fams.append(("random", random.getrandbits(16), random.getrandbits(16)))

    rows = []
    for name, x, y in fams:
        r = G(x, y)
        if r is None:
            continue
        g, dx, dyx, dyn = r
        rows.append((g, name, x, y, dx, dyx, dyn))

    rows.sort(key=lambda r: -r[0])
    print(f"\npairs measured: {len(rows)} (rest: some cost = inf/capped)")
    if not rows:
        return
    print(f"max G = {rows[0][0]}   (allowance 2*ceil(log2 |xy|) ~ 10 for 8+8 bits)")
    by = {}
    for g, name, *_ in rows:
        by.setdefault(name, []).append(g)
    print("\nper family:  n, max G, avg G")
    for name, gs in by.items():
        print(f"  {name:14s} n={len(gs):3d}  max={max(gs):2d}  avg={sum(gs)/len(gs):5.2f}")

    print("\ntop 12 gaps (G, family, x, y, DL(x), DL(y|x), DL(y|nodes(x))):")
    for r in rows[:12]:
        print(f"  G={r[0]:2d} {r[1]:14s} x={r[2]:#06x} y={r[3]:#06x}"
              f"  ({r[4]},{r[5]},{r[6]})")

    viol = [r for r in rows if r[0] > 10]
    print(f"\nallowance violations (G > 10): {len(viol)}")
    print("\nhonest wall: the avoider y* is found by EXHAUSTIVE search over the")
    print("size<=3 range.  Efficient generation of such pairs in general is the")
    print("open problem P4 (general-circuit range avoidance in FP^NP); nothing")
    print("here constructs it in polynomial time.")

if __name__ == "__main__":
    main()
