#!/usr/bin/env python3
"""
Experiment A' — chain-rule gap search, ROUTE 1 push.
Extends expA (10-op tape VM, exhaustive len<=5) with:
  * BFS enumeration with machine-state dedup -> programs up to length 8
  * loops: RPT2/REP1/REP0 as before (bounded repeats), plus real time prices
    per program (steps actually executed), so log-time diverges between programs
  * explicit test of the notebook Lemma-1 composition bound:
        Delta_Kt(x,y) = Kt(x|y)+Kt(y)-Kt(xy)  <=  2*ceil(log2|xy|) + c
    and correlation with shared bit-blocks (sigma) between x and y.

Question: with loops and longer programs (wider time-price spread), does the
gap ever exceed the plain-K O(log) allowance?  (A genuine omega(log) family
would be the chain-rule counterexample of p-vs-np-final-attempt.md Route 2.)
"""
import math, time
from collections import defaultdict

W0, W1, L, R, F, E, E2, RPT2, REP1, REP0 = range(10)
OPN = "W0 W1 L R F E E2 RPT2 REP1 REP0".split()
TAPE = 16
MAXLEN = 8
MAXSTEPS = 200
OUTCAP = 10
MAXSTATES = 600000   # per layer safety cap (report if hit)

def run_from(state, ops):
    """Execute ops starting from a saved state; return final state or None."""
    tape, head, out, last, steps = state
    tape = list(tape); out = list(out)
    for op in ops:
        if steps >= MAXSTEPS or len(out) > OUTCAP:
            return None
        if op in (RPT2, REP1, REP0):
            if last is None:
                continue
            reps = 2 if op == RPT2 else 8
            cond = None if op == RPT2 else (1 if op == REP1 else 0)
            for _ in range(reps):
                if steps >= MAXSTEPS or len(out) > OUTCAP:
                    break
                if cond is not None and tape[head] != cond:
                    break
                if not do_op(tape, head, out, last):
                    return None
                # head may move inside do_op -> re-read via mutable cell
                steps += 1
        else:
            if not do_op(tape, head, out, op):
                return None
            steps += 1
            last = op
    return (tuple(tape), head, tuple(out), last, steps)

# mutable-head trick: represent head as single-element list
def do_op(tape, head, out, op):
    h = head[0]
    if op == W0: tape[h] = 0
    elif op == W1: tape[h] = 1
    elif op == L: head[0] = max(0, h - 1)
    elif op == R: head[0] = min(TAPE - 1, h + 1)
    elif op == F: tape[h] ^= 1
    elif op == E: out.append(tape[h])
    elif op == E2:
        out.append(tape[h]); out.append(tape[min(TAPE - 1, h + 1)])
        head[0] = min(TAPE - 1, h + 2)
    return True

def run(prog, y=None):
    tape = [0] * TAPE
    if y:
        for i, b in enumerate(y):
            tape[i] = b
    head = [0]; out = []; steps = 0; last = None
    for op in prog:
        if steps >= MAXSTEPS or len(out) > OUTCAP:
            break
        if op in (RPT2, REP1, REP0):
            if last is None:
                continue
            reps = 2 if op == RPT2 else 8
            cond = None if op == RPT2 else (1 if op == REP1 else 0)
            for _ in range(reps):
                if steps >= MAXSTEPS or len(out) > OUTCAP:
                    break
                if cond is not None and tape[head[0]] != cond:
                    break
                do_op(tape, head, out, last); steps += 1
        else:
            do_op(tape, head, out, op); steps += 1; last = op
    return tuple(out), steps

def bfs_table(y=None):
    """Layered BFS over programs with state dedup; returns Kt, Kp dicts per output."""
    init_tape = tuple(([0] * TAPE if y is None else list(y) + [0] * (TAPE - len(y))))
    init = (init_tape, 0, tuple(), None, 0)
    # global best cost per (tape,head,out,last) to prune; per-layer frontier
    best_cost = {}
    frontier = [init]
    best_t, best_p = {}, {}
    truncated = False
    for Lp in range(1, MAXLEN + 1):
        nf = []
        for st in frontier:
            tape, head, out, last, steps = st
            for op in range(10):
                head_l = [head]
                tape_l = list(tape); out_l = list(out)
                steps2 = steps
                if op in (RPT2, REP1, REP0):
                    if last is None:
                        continue
                    reps = 2 if op == RPT2 else 8
                    cond = None if op == RPT2 else (1 if op == REP1 else 0)
                    dead = False
                    for _ in range(reps):
                        if steps2 >= MAXSTEPS or len(out_l) > OUTCAP:
                            dead = True; break
                        if cond is not None and tape_l[head_l[0]] != cond:
                            break
                        do_op(tape_l, head_l, out_l, last); steps2 += 1
                    if dead and not out_l:
                        continue
                    last2 = last
                else:
                    if steps2 >= MAXSTEPS or len(out_l) > OUTCAP:
                        continue
                    do_op(tape_l, head_l, out_l, op); steps2 += 1; last2 = op
                if not out_l or len(out_l) > OUTCAP:
                    continue
                out_t = tuple(out_l)
                ct = Lp + math.ceil(math.log2(steps2 + 1))
                cp = Lp
                if ct < best_t.get(out_t, 999):
                    best_t[out_t] = ct
                if cp < best_p.get(out_t, 999):
                    best_p[out_t] = cp
                key = (tuple(tape_l), head_l[0], out_t, last2)
                if best_cost.get(key, 999) <= ct:
                    continue
                best_cost[key] = ct
                nf.append((tuple(tape_l), head_l[0], out_t, last2, steps2))
        if len(nf) > MAXSTATES:
            nf.sort(key=lambda s: s[4])
            nf = nf[:MAXSTATES]
            truncated = True
        frontier = nf
        if not frontier:
            break
    return best_t, best_p, truncated

def bits(s):
    return tuple(int(c) for c in s)

def shared_blocks(x, y):
    """sigma: longest common contiguous block length / min(|x|,|y|)."""
    if not x or not y:
        return 0.0
    best = 0
    for i in range(len(x)):
        for j in range(len(y)):
            k = 0
            while i + k < len(x) and j + k < len(y) and x[i + k] == y[j + k]:
                k += 1
            best = max(best, k)
    return best / min(len(x), len(y))

def main():
    t0 = time.time()
    print("=== Experiment A' : loop-VM, BFS enumeration, composition-bound test ===")
    print(f"programs: all of length <= {MAXLEN} over {len(OPN)} ops, state-dedup BFS")
    Kt, Kp, trunc = bfs_table(None)
    print(f"unconditional: {len(Kt)} outputs; trunc={trunc}; {time.time()-t0:.1f}s")

    ys = [bits(f"{i:0{w}b}") for w in range(1, 5) for i in range(2 ** w)]
    Kt_cond, Kp_cond = {}, {}
    for y in ys:
        a, b, _ = bfs_table(y)
        Kt_cond[y], Kp_cond[y] = a, b
    print(f"conditional tables: {len(ys)} runs; {time.time()-t0:.1f}s")

    rows, n_inf = [], 0
    for y in ys:
        for w in range(1, 5):
            for i in range(2 ** w):
                x = bits(f"{i:0{w}b}")
                xy = x + y
                kt_xy, kt_y, kt_x_y = Kt.get(xy), Kt.get(y), Kt_cond[y].get(x)
                if None in (kt_xy, kt_y, kt_x_y):
                    n_inf += 1; continue
                dt = kt_x_y + kt_y - kt_xy
                dp = Kp_cond[y].get(x, 999) + Kp.get(y, 999) - Kp.get(xy, 999)
                sigma = shared_blocks(x, y)
                rows.append((dt, dp, x, y, kt_x_y, kt_y, kt_xy, sigma))
    rows.sort(key=lambda r: -r[0])
    n = len(rows)
    print(f"\npairs measured: {n}  (skipped inf: {n_inf})")
    if not rows:
        print("no pairs"); return
    max_t = rows[0][0]; max_p = max(r[1] for r in rows)
    avg_t = sum(r[0] for r in rows) / n
    avg_p = sum(r[1] for r in rows) / n
    print(f"max Delta_Kt = {max_t}   max Delta_plain = {max_p}")
    print(f"avg Delta_Kt = {avg_t:.2f}  avg Delta_plain = {avg_p:.2f}")

    # composition-bound test: Delta <= 2*ceil(log2|xy|) + c  with c = 4 (O(log) slack)
    viol = [r for r in rows if r[0] > 2 * math.ceil(math.log2(len(r[2]) + len(r[3]))) + 4]
    print(f"composition-bound violations (Delta > 2*ceil(log2|xy|)+4): {len(viol)}")
    for r in viol[:8]:
        print("   VIOL", r[0], "".join(map(str, r[2])), "".join(map(str, r[3])))

    print("\ntop 10 Kt gaps (Delta_Kt, Delta_plain, x, y, Kt(x|y),Kt(y),Kt(xy), sigma):")
    for r in rows[:10]:
        print(f"  {r[0]:3d} {r[1]:3d}  x={''.join(map(str,r[2]))} y={''.join(map(str,r[3]))}"
              f"  ({r[4]},{r[5]},{r[6]}) sigma={r[7]:.2f}")

    # correlation: sigma vs Delta_Kt
    hi = [r for r in rows if r[7] >= 0.6]; lo = [r for r in rows if r[7] < 0.6]
    if hi and lo:
        print(f"\nsigma>=0.6: n={len(hi)} avg D_Kt={sum(r[0] for r in hi)/len(hi):.2f}")
        print(f"sigma< 0.6: n={len(lo)} avg D_Kt={sum(r[0] for r in lo)/len(lo):.2f}")

    dist = defaultdict(int)
    for r in rows:
        dist[r[0]] += 1
    print("Delta_Kt distribution:", dict(sorted(dist.items())))
    print(f"\ntotal time {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
