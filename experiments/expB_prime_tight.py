#!/usr/bin/env python3
"""
Experiment B' — THR o THR SAT, ROUTE 1 push (mini-problem P5, tight regime).

Fixes expB's caveat (families B/C prune trivially): all thresholds are PINNED
AT THE FEASIBILITY BOUNDARY of the planted assignment:
    T_j = s_j(x*)      (layer-1 gate fires exactly when the assignment matches
                        x*'s weighted sum -- one bit-flip can flip the gate)
    T2  = sum w2_j a_j(x*)            (planted-boundary SAT)
    T2  = planted + 1  for the boundary-UNSAT family.
Now dead-gate pruning barely helps: a gate is 'dead' only when the remaining
free bits cannot restore the boundary.  This is the hard regime that a
Williams-style algorithm must survive at k = 8..12.

Raced: backtracking+feasibility-boxes vs vectorized brute force.
Reported: nodes visited, wall time, and the honest pruning slack.
"""
import random, time
try:
    import numpy as np
    HAS_NP = True
except ImportError:
    HAS_NP = False

random.seed(20261129)

def make_instance(n, k, kind):
    W = [[random.randint(-4, 4) for _ in range(n)] for _ in range(k)]
    xstar = [random.randint(0, 1) for _ in range(n)]
    s = [sum(W[j][i] * xstar[i] for i in range(n)) for j in range(k)]
    T = list(s)                                   # pinned at boundary
    w2 = [random.randint(-4, 4) for _ in range(k)]
    a = [int(s[j] >= T[j]) for j in range(k)]      # = 1 for all j
    planted = sum(w2[j] * a[j] for j in range(k))
    T2 = planted if kind == "A" else planted + 1
    return W, T, w2, T2, xstar

def brute(n, k, inst):
    W, T, w2, T2, _ = inst
    if HAS_NP:
        Wa = np.array(W, dtype=np.int32); Ta = np.array(T, dtype=np.int32)
        w2a = np.array(w2, dtype=np.int32)
        chunk = 1 << 20
        for base in range(0, 1 << n, chunk):
            m = min(chunk, (1 << n) - base)
            v = np.arange(base, base + m, dtype=np.uint32)
            bits = ((v[:, None] >> np.arange(n, dtype=np.uint32)) & 1).astype(np.int8)
            s = bits @ Wa.T
            acts = (s >= Ta).astype(np.int32)
            out = acts @ w2a
            hit = np.nonzero(out >= T2)[0]
            if hit.size:
                return True, int(v[hit[0]])
        return False, None
    for x in range(1 << n):
        xb = [(x >> i) & 1 for i in range(n)]
        acts = [int(sum(W[j][i] * xb[i] for i in range(n)) >= T[j]) for j in range(k)]
        if sum(w2[j] * acts[j] for j in range(k)) >= T2:
            return True, xb
    return False, None

def solve(n, k, inst, node_cap=4_000_000):
    W, T, w2, T2, _ = inst
    # per-gate: running partial sum (contribution of fixed bits), free count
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
        # feasibility box: for each gate, can it still fire? must it fire?
        lo = hi = 0
        for j in range(k):
            live_possible = partial[j] + maxrem[j] >= T[j]
            dead_possible = partial[j] + minrem[j] < T[j]
            if not live_possible and not dead_possible:
                return None                     # gate value undecidable => impossible
            contrib_live = max(0, w2[j]); contrib_dead = min(0, w2[j])
            if live_possible and dead_possible:
                lo += min(0, w2[j]); hi += max(0, w2[j])
            elif live_possible:
                lo += w2[j]; hi += w2[j]
            else:
                pass
        if hi < T2:
            return None                         # output unreachable
        if lo >= T2:
            return []                           # output guaranteed from here
        for b in (0, 1):
            np2 = list(partial)
            for j in range(k):
                np2[j] += W[j][i] * b
            # shrink remaining ranges
            saved_max = maxrem[:]; saved_min = minrem[:]
            for j in range(k):
                maxrem[j] -= max(0, W[j][i]); minrem[j] -= min(0, W[j][i])
            r = rec(i + 1, np2)
            for j in range(k):
                maxrem[j] = saved_max[j]; minrem[j] = saved_min[j]
            if r is not None:
                return [b] + r
        return None
    try:
        r = rec(0, partial)
        return (r is not None), nodes[0], False
    except OverflowError:
        return None, nodes[0], True

def main():
    print("=== Experiment B' : THR o THR, tight boundary-pinned instances ===")
    print(f"numpy: {HAS_NP}")
    hdr = f"{'kind':5s} {'n':>3s} {'k':>3s} | {'sat':>5s} {'nodes':>9s} {'time':>7s} | {'brute_t':>8s} {'slack':>9s}"
    print(hdr); print("-" * len(hdr))
    for kind in ("A", "B"):
        for n in (16, 20, 24):
            for k in (8, 10, 12):
                inst = make_instance(n, k, kind)
                t0 = time.time()
                sat, nodes, cap = solve(n, k, inst)
                t_solve = time.time() - t0
                t0 = time.time()
                bsat, _ = brute(n, k, inst)
                t_brute = time.time() - t0
                if sat is not None and sat != bsat:
                    print(f"MISMATCH kind={kind} n={n} k={k}: solver={sat} brute={bsat}")
                slack = f"{t_brute / t_solve:8.0f}x" if t_solve > 0 else "inf"
                sat_s = "?" if sat is None else str(sat)
                mark = " (cap)" if cap else ""
                print(f"{kind:5s} {n:3d} {k:3d} | {sat_s:>5s} {nodes:9d}{mark:6s} "
                      f"{t_solve:6.2f}s | {t_brute:7.2f}s {slack:>9s}")
    print("\nfamily A = planted-boundary SAT (T_j = s_j(x*), T2 = planted)")
    print("family B = boundary-UNSAT (same, T2 = planted+1)")
    print("note: brute force is chunked numpy; solver is Python backtracking.")

if __name__ == "__main__":
    main()
