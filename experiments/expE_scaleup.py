#!/usr/bin/env python3
"""
expE_scaleup.py — item 8 of the missing-things audit: scale the exact NAND search
beyond three variables, and measure the **tree vs DAG** gap that `Circuits.lean`
formalizes.

Three exact computations, integer arithmetic on truth tables, no randomness:

1. RE-DERIVE THE LEAN RESULT.  The Lean development (`Search.lean`) works over
   the five free leaves 0x00, 0xff, 0xaa, 0xcc, 0xf0 on three variables.  This
   script re-runs that exact search from scratch and must reproduce the
   histogram Lean proves: [5,6,12,25,31,54,38,35,19,17,7,4,1,1,1], parity3 = 14,
   majority3 = 6.  If it does not, one of the two is wrong.

2. SCALE-UP.  The same layer enumeration on the *four-variable* model (six
   literals, 65,536 functions), with a time budget.  Every function absent from
   layers 0..S has minimum formula size > S: a certified lower bound.

3. TREE vs DAG at n = 4: an explicit parity4 wiring, counted both ways.

No floating point, no heuristics, no randomness anywhere.
"""

import sys
import time

BUDGET = int(sys.argv[1]) if len(sys.argv) > 1 else 180

LEAN_LEAVES_3 = [0x00, 0xFF, 0xAA, 0xCC, 0xF0]
LEAN_HISTOGRAM = [5, 6, 12, 25, 31, 54, 38, 35, 19, 17, 7, 4, 1, 1, 1]


# ---------------------------------------------------------------- model bits

def init_layers(bits, leaves):
    """Layer 0 = the free leaves."""
    layers = [dict() for _ in range(bits + 1)]
    for t in leaves:
        layers[0][t] = True
    return layers


def cover(bits, leaves, max_size, budget, label):
    """Exact layers L_s; returns (layers, seen, last_s, timed_out)."""
    mask = (1 << (1 << bits)) - 1
    total = 1 << (1 << bits)
    layers = init_layers(max_size, leaves)
    seen = set(layers[0])
    t0 = time.time()
    for s in range(1, max_size + 1):
        cur = set()
        for i in range(s):
            j = s - 1 - i
            if i > j:
                continue                      # NAND is commutative
            Li, Lj = layers[i], layers[j]
            for a in Li:
                for b in Lj:
                    f = (~(a & b)) & mask
                    if f not in seen and f not in cur:
                        cur.add(f)
        seen.update(cur)
        layers[s] = cur
        dt = time.time() - t0
        print(f"  {label} L{s:2d}: {len(cur):6d} new  ({len(seen):6d}/{total})  [{dt:.1f}s]")
        if len(seen) == total:
            return layers, seen, s, False
        if dt > budget:
            return layers, seen, s, True
    return layers, seen, max_size, False


def size_of(layers, tt):
    for s, layer in enumerate(layers):
        if tt in layer:
            return s
    return None


def truth(pred, bits):
    return sum((1 << a) for a in range(1 << bits) if pred(a))


# ------------------------------------------------------------- formulas (3.)

class F:
    __slots__ = ("tt", "name", "kids")

    def __init__(self, tt, name, kids=()):
        self.tt, self.name, self.kids = tt, name, kids


def lit(i, neg, bits):
    tt = truth(lambda a: (((a >> i) & 1) ^ (1 if neg else 0)) == 1, bits)
    return F(tt, f"{'~' if neg else ''}x{i}")


def NAND(a, b, bits):
    mask = (1 << (1 << bits)) - 1
    return F((~(a.tt & b.tt)) & mask, f"({a.name}↑{b.name})", (a, b))


def tree_size(f):
    """Gates in the fully unfolded formula tree (shared objects duplicated)."""
    return 0 if not f.kids else tree_size(f.kids[0]) + tree_size(f.kids[1]) + 1


def dag_size(f, acc=None):
    """Distinct gate objects — the DAG reading."""
    if acc is None:
        acc = set()
    if f.kids:
        if id(f) in acc:
            return acc
        acc.add(id(f))
        for k in f.kids:
            dag_size(k, acc)
    return acc


def xorN(a, b, bits):
    t = NAND(a, b, bits)
    return NAND(NAND(a, t, bits), NAND(b, t, bits), bits)


def parity_witness(bits):
    cur = [lit(i, False, bits) for i in range(bits)]
    while len(cur) > 1:
        nxt = [xorN(cur[i], cur[i + 1], bits) for i in range(0, len(cur) - 1, 2)]
        if len(cur) % 2:
            nxt.append(cur[-1])
        cur = nxt
    return cur[0]


# ------------------------------------------------------------------ main

def main():
    print(__doc__)
    rc = 0

    # ---------- 1. reproduce the Lean-proved 3-variable results ----------
    print("=" * 72)
    print("1. RE-DERIVE the Lean result (5 free leaves, 3 variables, 256 functions)")
    print("=" * 72)
    layers3, _, _, _ = cover(3, LEAN_LEAVES_3, 16, 1e9, "n=3")
    hist = [len(layers3[s]) for s in range(len(layers3))]
    while hist and hist[-1] == 0:
        hist.pop()
    print(f"\n  histogram    = {hist}")
    print(f"  Lean proves  = {LEAN_HISTOGRAM}")
    print(f"  sum          = {sum(hist)} (must be 256)")
    if hist != LEAN_HISTOGRAM or sum(hist) != 256:
        print("  MISMATCH: Python and Lean disagree on the exact size distribution")
        rc = 1
    else:
        print("  OK: exact agreement with the Lean-proved histogram")

    p3 = truth(lambda a: bin(a).count("1") % 2 == 1, 3)
    m3 = truth(lambda a: bin(a).count("1") >= 2, 3)
    sp3, sm3 = size_of(layers3, p3), size_of(layers3, m3)
    print(f"  parity3 exact size   = {sp3} (Lean: 14)")
    print(f"  majority3 exact size = {sm3} (Lean: 6)")
    if (sp3, sm3) != (14, 6):
        print("  MISMATCH vs Lean")
        rc = 1

    # ---------- 2. scale up to four variables ----------
    print()
    print("=" * 72)
    print("2. SCALE-UP: four variables (six literals, 65,536 functions)")
    print("=" * 72)
    layers4, seen4, reached4, timed = cover(4, [truth(lambda a, i=i: (a >> i) & 1 == 1, 4)
                                                for i in range(4)], 0, 1e9, "n=4 setup")
    # rebuild properly with both polarities as layer 0
    lit4 = [truth(lambda a, i=i: ((a >> i) & 1) == 1, 4) for i in range(4)]
    lit4 += [((~t) & 0xFFFF) for t in lit4]
    layers4, seen4, reached4, timed = cover(4, lit4, 16, BUDGET, "n=4")

    print(f"\n  certified: {len(seen4)} of 65536 functions have exact formula size "
          f"<= {reached4}")
    print(f"  certified: the remaining {65536 - len(seen4)} need > {reached4} gates")

    parity4 = truth(lambda a: bin(a).count("1") % 2 == 1, 4)
    majority4 = truth(lambda a: bin(a).count("1") >= 2, 4)
    p4, m4 = size_of(layers4, parity4), size_of(layers4, majority4)
    print(f"  parity4   exact size (if <= {reached4}): {p4}")
    print(f"  majority4 exact size (if <= {reached4}): {m4}")
    if m4 is not None:
        print(f"  CERTIFIED: majority4 needs exactly {m4} NAND formula gates")
    if p4 is None:
        print(f"  CERTIFIED: parity4 needs more than {reached4} NAND formula gates")

    # ---------- 3. tree vs DAG ----------
    print()
    print("=" * 72)
    print("3. TREE (formula) vs DAG (circuit) at n = 4")
    print("=" * 72)

    def report(f, name, exact, target):
        ts, ds = tree_size(f), len(dag_size(f))
        print(f"  {name} witness: tree {ts:3d} gates, DAG {ds:3d} nodes, "
              f"computes {name}: {f.tt == target}")
        if f.tt != target:
            return False
        if exact is not None:
            print(f"    exact minimum formula size = {exact}; "
                  f"witness is {ts - exact} gates above optimal")
        else:
            print(f"    no formula of <= {reached4} gates exists, "
                  f"so the DAG/tree gap is at least {reached4 + 1 - ds} at this witness")
            print(f"    certified interval for the true minimum: "
                  f"[{reached4 + 1}, {ts}]")
        return True

    ok = report(parity_witness(4), "parity4", p4, parity4)
    rc = rc if ok else 1

    # majority4 witness: x0x1 + x2x3 + (x0|x1)(x2|x3), in NANDs
    bits = 4
    xs = [lit(i, False, bits) for i in range(bits)]
    AND = lambda a, b: NAND(NAND(a, b, bits), NAND(a, b, bits), bits)
    OR = lambda a, b: NAND(NAND(a, a, bits), NAND(b, b, bits), bits)
    p01, p23 = AND(xs[0], xs[1]), AND(xs[2], xs[3])
    o01, o23 = OR(xs[0], xs[1]), OR(xs[2], xs[3])
    mw = OR(OR(p01, p23), AND(o01, o23))
    print()
    ok = report(mw, "majority4", m4, majority4)
    rc = rc if ok else 1

    print()
    print("  reading: the DAG number is a circuit upper bound; the tree number is "
          "what\n  `MinSize` measures.  They are different measures, which is why "
          "Circuits.lean\n  had to be added, and why a DAG lower bound is still open.")
    print()
    print("expE: DONE" if rc == 0 else "expE: MISMATCH")
    return rc


if __name__ == "__main__":
    sys.exit(main())
