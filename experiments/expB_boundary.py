#!/usr/bin/env python3
"""
Experiment B'' — THR o THR, TRUE boundary instances (the missing stress test).

Fixes expB' caveat: the output threshold is pinned at the EXACT feasibility
boundary, computed by enumerating achievable activation vectors:
    maxval = max over x of w2 . a(x)
    T2 = maxval      -> boundary-SAT   (only optimal assignments satisfy)
    T2 = maxval + 1  -> boundary-UNSAT (solver must PROVE unsat just above
                                       the true maximum -- the hard regime)
All layer-1 thresholds stay pinned at T_j = s_j(x*).
Race: backtracking+feasibility-boxes vs chunked-vectorized brute force.
"""
import random, time
try:
    import numpy as np
    HAS_NP = True
except ImportError:
    HAS_NP = False

random.seed(20261129)

def make_instance(n, k):
    W = [[random.randint(-4, 4) for _ in range(n)] for _ in range(k)]
    xstar = [random.randint(0, 1) for _ in range(n)]
    s = [sum(W[j][i] * xstar[i] for i in range(n)) for j in range(k)]
    T = list(s)                                   # boundary-pinned gates
    w2 = [random.randint(-4, 4) for _ in range(k)]
    return W, T, w2, xstar

def true_max_and_brute_py(n, k, inst, T2, chunk=1 << 16):
    """Pure-stdlib fallback for true_max_and_brute (used when numpy is absent).

    Same semantics, no vectorization: enumerates assignments, builds each
    activation vector, and tracks (sat, argmax, maxval) exactly as the numpy
    version does.  Slower, so callers should not expect numpy timings.
    """
    W, T, w2, _ = inst
    maxval = -10**9; argmax = None; sat = None
    t0 = time.time()
    for base in range(0, 1 << n, chunk):
        m = min(chunk, (1 << n) - base)
        for v in range(base, base + m):
            acts = [1 if sum(W[j][i] for i in range(n) if (v >> i) & 1) >= T[j] else 0
                    for j in range(k)]
            out = sum(w2[j] * acts[j] for j in range(k))
            if out > maxval:
                maxval = out; argmax = v
            if T2 is not None and out >= T2 and sat is None:
                sat = v
    return (sat is not None), argmax, maxval, time.time() - t0


def true_max_and_brute(n, k, inst, T2):
    """One numpy pass: activation vectors -> output values; returns (sat, argmax, maxval, time)."""
    if not HAS_NP:
        return true_max_and_brute_py(n, k, inst, T2)
    W, T, w2, _ = inst
    Wa = np.array(W, dtype=np.int32); Ta = np.array(T, dtype=np.int32)
    w2a = np.array(w2, dtype=np.int32)
    maxval = -10**9; argmax = None; sat = None
    chunk = 1 << 20
    t0 = time.time()
    for base in range(0, 1 << n, chunk):
        m = min(chunk, (1 << n) - base)
        v = np.arange(base, base + m, dtype=np.uint32)
        bits = ((v[:, None] >> np.arange(n, dtype=np.uint32)) & 1).astype(np.int8)
        s = bits @ Wa.T
        acts = (s >= Ta).astype(np.int32)
        out = acts @ w2a
        j = int(np.argmax(out))
        if int(out[j]) > maxval:
            maxval = int(out[j]); argmax = int(v[j])
        if T2 is not None:
            hit = np.nonzero(out >= T2)[0]
            if hit.size and sat is None:
                sat = int(v[hit[0]])
    return (sat is not None), argmax, maxval, time.time() - t0

def solve(n, k, inst, T2, node_cap=8_000_000):
    W, T, w2, _ = inst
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
            cl = max(0, w2[j]); cd = min(0, w2[j])
            if live_possible and dead_possible: lo += cd; hi += cl
            elif live_possible:                 lo += w2[j]; hi += w2[j]
            else:                               pass   # forced dead: contributes 0
        if hi < T2: return None
        if lo >= T2: return []
        for b in (0, 1):
            np2 = list(partial)
            for j in range(k): np2[j] += W[j][i] * b
            saved_max = maxrem[:]; saved_min = minrem[:]
            for j in range(k):
                maxrem[j] -= max(0, W[j][i]); minrem[j] -= min(0, W[j][i])
            r = rec(i + 1, np2)
            for j in range(k):
                maxrem[j] = saved_max[j]; minrem[j] = saved_min[j]
            if r is not None: return [b] + r
        return None
    try:
        r = rec(0, partial)
        return (r is not None), nodes[0], False
    except OverflowError:
        return None, nodes[0], True

def main():
    print("=== Experiment B'' : TRUE boundary-SAT / boundary-UNSAT THR o THR ===")
    hdr = (f"{'kind':12s} {'n':>3s} {'k':>3s} | {'maxval':>6s} {'sat':>5s} "
           f"{'nodes':>9s} {'t_solve':>7s} | {'brute_t':>7s} {'slack':>8s}")
    print(hdr); print("-" * len(hdr))
    # The brute-force reference scales 2^n (n=24 costs ~190 s per scan), so the
    # default ladder stops at n=20; EXB_FULL=1 adds the n=24 rung.
    import os
    full = os.environ.get("EXB_FULL") == "1"
    ladder = (16, 20, 24) if full else (16, 20)
    for n in ladder:
        for k in (8, 10, 12):
            inst = make_instance(n, k)
            _, _, maxval, t_scan = true_max_and_brute(n, k, inst, None)
            for kind, T2 in (("boundary-SAT", maxval), ("boundary-UNSAT", maxval + 1)):
                t0 = time.time()
                sat, nodes, cap = solve(n, k, inst, T2)
                t_solve = time.time() - t0
                t0 = time.time()
                bsat, _, _, _ = true_max_and_brute(n, k, inst, T2)
                t_brute = time.time() - t0
                if sat is not None and sat != bsat:
                    print(f"MISMATCH {kind} n={n} k={k}: solver={sat} brute={bsat}")
                slack = f"{t_brute / t_solve:7.0f}x" if t_solve > 0 else "inf"
                sat_s = "?" if sat is None else str(sat)
                mark = "(cap)" if cap else ""
                print(f"{kind:12s} {n:3d} {k:3d} | {maxval:6d} {sat_s:>5s} "
                      f"{nodes:8d}{mark:5s} {t_solve:6.2f}s | {t_brute:6.2f}s {slack:>8s}")
    print("\nnote: maxval computed by full activation scan (numpy chunked);")
    print("boundary-UNSAT forces the solver to PROVE unsat at max+1 -- worst case.")
    print(f"scan cost per instance ~{t_scan:.2f}s (not counted in slack).")

if __name__ == "__main__":
    main()
