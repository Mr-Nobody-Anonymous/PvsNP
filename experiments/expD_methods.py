#!/usr/bin/env python3
"""
Experiment D — all-methods probes.

D1. P=NP BRANCH: run the best solver on UNSTRUCTURED random THR o THR
    instances as n grows.  If any regime scaled polynomially it would be the
    discovery of the century; the honest expectation is an exponential wall.
    We measure where the wall is.

D2. NATURAL-PROOFS ROUTE: Chow's 'almost-natural' spectrum says density
    2^{-q(n)} properties can escape Razborov-Rudich.  At toy scale we measure
    the two candidate cheap properties on all 2^16 functions:
      * algebraic degree (ANF, Mobius transform) -- is degree a useful
        lower-bound property against size-<=3 formulas?
      * density of 'hard' functions (minsize >= 4) = 1 - 143/65536.
"""
import math, random, time

try:
    import numpy as np
    HAS_NP = True
except ImportError:
    HAS_NP = False

random.seed(20261129)

# ---------- D1: solver wall on random instances ----------

def make_random(n, k):
    W = [[random.randint(-4, 4) for _ in range(n)] for _ in range(k)]
    T = [random.randint(-2 * n, 2 * n) for _ in range(k)]
    w2 = [random.randint(-4, 4) for _ in range(k)]
    T2 = random.randint(-4 * k, 4 * k)
    return W, T, w2, T2

def solve(n, k, inst, node_cap=2_000_000):
    W, T, w2, T2 = inst
    partial = [0] * k
    maxrem = [sum(max(0, W[j][i]) for i in range(n)) for j in range(k)]
    minrem = [sum(min(0, W[j][i]) for i in range(n)) for j in range(k)]
    nodes = [0]
    def rec(i, partial):
        nodes[0] += 1
        if nodes[0] > node_cap:
            raise OverflowError
        if i == n:
            acts = [int(partial[j] >= T[j]) for j in range(k)]
            return [] if sum(w2[j] * acts[j] for j in range(k)) >= T2 else None
        lo = hi = 0
        for j in range(k):
            live_possible = partial[j] + maxrem[j] >= T[j]
            dead_possible = partial[j] + minrem[j] < T[j]
            if not live_possible and not dead_possible:
                return None
            if live_possible and dead_possible: lo += min(0, w2[j]); hi += max(0, w2[j])
            elif live_possible:                 lo += w2[j]; hi += w2[j]
            else:                               pass
        if hi < T2: return None
        if lo >= T2: return []
        for b in (0, 1):
            np2 = list(partial)
            for j in range(k): np2[j] += W[j][i] * b
            smax = maxrem[:]; smin = minrem[:]
            for j in range(k):
                maxrem[j] -= max(0, W[j][i]); minrem[j] -= min(0, W[j][i])
            r = rec(i + 1, np2)
            for j in range(k):
                maxrem[j] = smax[j]; minrem[j] = smin[j]
            if r is not None: return [b] + r
        return None
    try:
        return (rec(0, partial) is not None), nodes[0], False
    except OverflowError:
        return None, nodes[0], True

def d1():
    print("=== D1 : solver wall on UNSTRUCTURED random THR o THR (P=NP branch) ===")
    k = 12
    print(f"{'n':>3s} {'nodes_med':>10s} {'nodes_max':>10s} {'capped':>7s} "
          f"{'sat':>5s} {'nodes/n':>8s} {'ratio':>6s}")
    prev = None
    for n in range(12, 27, 2):
        ns = []
        cap = 0
        sat = 0
        for trial in range(5):
            inst = make_random(n, k)
            s, nodes, capped = solve(n, k, inst)
            ns.append(nodes)
            cap += capped
            sat += (s is True)
        ns.sort()
        med = ns[len(ns) // 2]
        ratio = f"{med / prev:5.1f}x" if prev else "  --"
        print(f"{n:3d} {med:10d} {ns[-1]:10d} {cap:7d} {sat:5d} "
              f"{med / n:8.0f} {ratio:>6s}")
        prev = med
    print("ratio = median node growth per +2 bits.  Poly scaling would keep")
    print("ratio near 1; a wall shows ratio ~ 2^(2c) and 'capped' counts rising.")

# ---------- D2: natural-proofs probes on all 2^16 functions ----------

def anf_degree(f):
    """Algebraic degree via Mobius transform over GF(2)^4."""
    a = [ (f >> i) & 1 for i in range(16) ]
    for bit in range(4):
        for mask in range(16):
            if mask >> bit & 1:
                a[mask] ^= a[mask ^ (1 << bit)]
    deg = 0
    for mask in range(16):
        if a[mask]:
            deg = max(deg, bin(mask).count("1"))
    return deg

def d2():
    print("\n=== D2 : natural-proofs route -- cheap properties at toy scale ===")
    t0 = time.time()
    deg = [anf_degree(f) for f in range(65536)]
    dist = {}
    for d in deg:
        dist[d] = dist.get(d, 0) + 1
    print("algebraic degree distribution over all 65536 functions:")
    print(" ", dict(sorted(dist.items())))
    # size <= 3 formula universe (143 functions) -- recompute quickly
    MASK = 0xFFFF
    def nand(a, b): return MASK - (a & b)
    basis = [0, MASK, 0xAAAA, 0xCCCC, 0xF0F0, 0xFF00]
    best = {v: 0 for v in basis}
    levels = [set(basis)]
    for s in range(1, 4):
        cur = set()
        for s1 in range(s):
            s2 = s - 1 - s1
            for a in levels[s1]:
                for b in levels[s2]:
                    v = nand(a, b)
                    if v not in best:
                        best[v] = s
                        cur.add(v)
        levels.append(cur)
    small = list(best)
    d_small = [deg[v] for v in small]
    print(f"size<=3 formulas: {len(small)} functions; degrees seen: "
          f"min={min(d_small)} max={max(d_small)}")
    top = [v for v in range(65536) if deg[v] == 4]
    hit = sum(1 for v in top if v in best)
    print(f"degree-4 functions: {len(top)}  (density {len(top)/65536:.3f}); "
          f"computable by size<=3 formulas: {hit}")
    print(f"hard (minsize>=4) density = {1 - len(small)/65536:.4f} "
          f"(the true 'hard' property -- decidable here only by brute force)")
    print(f"time {time.time()-t0:.1f}s")
    print("\nreading: degree saturates at n=4 and size<=3 formulas ALREADY reach")
    print("degree 4 -- so degree-based properties are useless as lower-bound")
    print("properties against formulas here (consistent with RR: large + useful")
    print("+ cheap cannot all hold).  The genuinely useful property (minsize>=4)")
    print("has density ~0.998 but is decidable only by exhaustive search --")
    print("scaling that brute force to circuits is the open problem P2/P3.")

if __name__ == "__main__":
    d1()
    d2()
