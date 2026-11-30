#!/usr/bin/env python3
"""
Experiment B — SAT algorithms for depth-2 threshold circuits (THR o THR),
the mini-problem P5 of p-vs-np-roadmap.md.

Question: can structure-exploiting search beat brute force 2^n on instances
with few gates (the wire-budget regime n^{1+eps} of the roadmap), the way
Williams' method needs for the ACC^0 -> TC^0 climb?

Algorithms raced:
  (1) brute force over all x in {0,1}^n (chunk-vectorized if numpy present)
  (2) backtracking with threshold-feasibility pruning:
        after fixing the first j bits, each layer-1 gate has a partial sum;
        a gate is dead/forced when even the best/worst completion of the free
        bits cannot cross its threshold;  prune when the output gate can no
        longer be reached under any achievable activation vector.

Instance families:
  A. planted-SAT   -- x* planted by fixing the output threshold
  B. forced-UNSAT  -- every layer-1 gate impossible, output threshold > 0
  C. random        -- ~50/50 SAT/UNSAT in practice
"""
import random
import time

try:
    import numpy as np
    HAS_NP = True
except ImportError:
    HAS_NP = False

random.seed(20261129)


def make_instance(n, k, kind):
    W = [[random.randint(-8, 8) for _ in range(n)] for _ in range(k)]   # layer-1 weights
    T = [random.randint(-4 * n, 4 * n) for _ in range(k)]               # layer-1 thresholds
    w2 = [random.randint(-8, 8) for _ in range(k)]                      # output weights
    if kind == "B":
        for j in range(k):
            T[j] = sum(abs(w) for w in W[j]) + 1          # gate j never fires
        T2 = 1                                             # output needs >= 1
    else:
        T2 = random.randint(-8 * k, 8 * k)
        if kind == "A":
            xstar = [random.randint(0, 1) for _ in range(n)]
            acts = [int(sum(W[j][i] * xstar[i] for i in range(n)) >= T[j]) for j in range(k)]
            T2 = sum(w2[j] * acts[j] for j in range(k))   # exactly satisfiable by x*
    return W, T, w2, T2


def brute(n, k, inst):
    W, T, w2, T2 = inst
    if HAS_NP:
        Wa = np.array(W, dtype=np.int32)
        Ta = np.array(T, dtype=np.int32)
        w2a = np.array(w2, dtype=np.int32)
        chunk = 1 << 20
        for base in range(0, 1 << n, chunk):
            m = min(chunk, (1 << n) - base)
            idx = np.arange(base, base + m, dtype=np.uint32)
            bits = ((idx[:, None] >> np.arange(n, dtype=np.uint32)) & 1).astype(np.int32)
            acts = (bits @ Wa.T >= Ta).astype(np.int32)
            if np.any(acts @ w2a >= T2):
                return True
        return False
    for v in range(1 << n):
        acts = [int(sum(W[j][i] * ((v >> i) & 1) for i in range(n)) >= T[j]) for j in range(k)]
        if sum(w2[j] * acts[j] for j in range(k)) >= T2:
            return True
    return False


def backtrack(n, k, inst):
    W, T, w2, T2 = inst
    nodes = [0]
    # precompute for pruning: max/min achievable completion sums
    absW = [[abs(w) for w in Wj] for Wj in W]

    def feas_gate(j, partial, fixed):
        # can gate j still fire? can it still stay off?
        best = partial + sum(absW[j][fixed:])
        worst = partial - sum(absW[j][fixed:])
        return (best >= T[j]), (worst < T[j])   # (can_be_1, can_be_0)

    def rec(fixed, partials):
        nodes[0] += 1
        can1 = []
        can0 = []
        for j in range(k):
            a, b = feas_gate(j, partials[j], fixed)
            can1.append(a)
            can0.append(b)
        # can the output gate still be reached?
        best_out = 0
        for j in range(k):
            if can1[j] and w2[j] > 0:
                best_out += w2[j]
            if can0[j] and w2[j] < 0:
                best_out += w2[j]        # prefer gate j = 0 when w2[j] < 0
        if best_out < T2:
            return False
        if fixed == n:
            acts = [int(partials[j] >= T[j]) for j in range(k)]
            return sum(w2[j] * acts[j] for j in range(k)) >= T2
        i = fixed
        for b in (0, 1):
            newp = [partials[j] + W[j][i] * b for j in range(k)]
            if rec(fixed + 1, newp):
                return True
        return False

    sat = rec(0, [0] * k)
    return sat, nodes[0]


def main():
    print("=== Experiment B: THR o THR SAT algorithms ===")
    print(f"numpy: {HAS_NP}")
    for n, k in [(16, 5), (20, 5), (24, 5)]:
        for kind in ["A", "B", "C"]:
            inst = make_instance(n, k, kind)
            t0 = time.time()
            r1 = brute(n, k, inst)
            t1 = time.time() - t0
            t0 = time.time()
            r2, nodes = backtrack(n, k, inst)
            t2 = time.time() - t0
            agree = "OK " if r1 == r2 else "MISMATCH!"
            print(f"n={n:2d} k={k} kind={kind}: brute={r1} ({t1:.2f}s)  "
                  f"backtrack={r2} ({t2:.2f}s, {nodes} nodes)  {agree}  "
                  f"speedup x{t1/max(t2,1e-9):.1f}")
    print("\nnote: speedup on forced-UNSAT is the regime Williams-type methods exploit;")


if __name__ == "__main__":
    main()
