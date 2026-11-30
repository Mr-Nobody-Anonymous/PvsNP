#!/usr/bin/env python3
"""
Experiment A'' — counterexample search for the wire-clustering bound at scale,
plus the TRUE sharing parameter.

Changes vs expA':
  * conditional strings y up to 5 bits (62 tables) -> ~2000 measurable pairs
  * realized sharing ratio  r = Delta_Kt / (Kt(x) + Kt(y))   [true shared cost]
  * slack distribution per pair:  slack = 2*ceil(log2|xy|) + 4 - Delta_Kt
    (the composition bound FAILS iff slack < 0 anywhere)
  * correlation of Delta_Kt with substring-sigma vs realized sharing r
"""
import math, time
from collections import defaultdict

W0, W1, L, R, F, E, E2, RPT2, REP1, REP0 = range(10)
TAPE = 16
MAXLEN = 8
MAXSTEPS = 200
OUTCAP = 10
MAXSTATES = 600000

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

def bfs_table(y=None):
    init_tape = tuple(([0] * TAPE if y is None else list(y) + [0] * (TAPE - len(y))))
    init = (init_tape, 0, tuple(), None, 0)
    best_cost = {}
    frontier = [init]
    best_t, best_p = {}, {}
    for Lp in range(1, MAXLEN + 1):
        nf = []
        for st in frontier:
            tape, head, out, last, steps = st
            for op in range(10):
                head_l = [head]; tape_l = list(tape); out_l = list(out)
                steps2 = steps
                if op in (RPT2, REP1, REP0):
                    if last is None: continue
                    reps = 2 if op == RPT2 else 8
                    cond = None if op == RPT2 else (1 if op == REP1 else 0)
                    dead = False
                    for _ in range(reps):
                        if steps2 >= MAXSTEPS or len(out_l) > OUTCAP:
                            dead = True; break
                        if cond is not None and tape_l[head_l[0]] != cond: break
                        do_op(tape_l, head_l, out_l, last); steps2 += 1
                    if dead and not out_l: continue
                    last2 = last
                else:
                    if steps2 >= MAXSTEPS or len(out_l) > OUTCAP: continue
                    do_op(tape_l, head_l, out_l, op); steps2 += 1; last2 = op
                if not out_l or len(out_l) > OUTCAP: continue
                out_t = tuple(out_l)
                ct = Lp + math.ceil(math.log2(steps2 + 1))
                if ct < best_t.get(out_t, 999): best_t[out_t] = ct
                if Lp < best_p.get(out_t, 999): best_p[out_t] = Lp
                key = (tuple(tape_l), head_l[0], out_t, last2)
                if best_cost.get(key, 999) <= ct: continue
                best_cost[key] = ct
                nf.append((tuple(tape_l), head_l[0], out_t, last2, steps2))
        if len(nf) > MAXSTATES:
            nf.sort(key=lambda s: s[4]); nf = nf[:MAXSTATES]
        frontier = nf
        if not frontier: break
    return best_t, best_p

def bits(s): return tuple(int(c) for c in s)

def shared_blocks(x, y):
    if not x or not y: return 0.0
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
    print("=== Experiment A'' : bound counterexample search + true sharing ===")
    Kt, Kp = bfs_table(None)
    ys = [bits(f"{i:0{w}b}") for w in range(1, 6) for i in range(2 ** w)]
    Kt_cond = {}
    for y in ys:
        Kt_cond[y], _ = bfs_table(y)
    print(f"unconditional {len(Kt)} outputs; {len(ys)} conditional tables; {time.time()-t0:.0f}s")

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
                slack = 2 * math.ceil(math.log2(len(xy))) + 4 - dt
                r = dt / max(1, kt_y)             # realized sharing vs the y-part
                sigma = shared_blocks(x, y)
                rows.append((dt, slack, r, sigma, x, y))
    print(f"pairs: {len(rows)}  (inf: {n_inf})")
    if not rows: return
    max_dt = max(r[0] for r in rows)
    min_slack = min(r[1] for r in rows)
    print(f"max Delta_Kt = {max_dt};  MIN slack vs bound = {min_slack}"
          f"  (bound fails iff < 0)")
    viol = [r for r in rows if r[1] < 0]
    print(f"composition-bound violations: {len(viol)}")
    slacks = defaultdict(int)
    for r in rows: slacks[r[1]] += 1
    print("slack distribution:", dict(sorted(slacks.items())))

    # realized sharing vs substring sigma
    hi_r = [r for r in rows if r[2] >= 0.4]; lo_r = [r for r in rows if r[2] < 0.4]
    hi_s = [r for r in rows if r[3] >= 0.6]; lo_s = [r for r in rows if r[3] < 0.6]
    def avg(g, i): return sum(r[i] for r in g) / len(g) if g else float('nan')
    print(f"\nrealized sharing r>=0.4 : n={len(hi_r):4d}  avg Delta={avg(hi_r,0):.2f}")
    print(f"realized sharing r< 0.4 : n={len(lo_r):4d}  avg Delta={avg(lo_r,0):.2f}")
    print(f"substring sigma>=0.6    : n={len(hi_s):4d}  avg Delta={avg(hi_s,0):.2f}")
    print(f"substring sigma< 0.6    : n={len(lo_s):4d}  avg Delta={avg(lo_s,0):.2f}")
    rows.sort(key=lambda r: -r[0])
    print("\ntop 8 gaps (Delta, slack, r, sigma, x, y):")
    for r in rows[:8]:
        print(f"  {r[0]:3d} slack={r[1]:3d} r={r[2]:.2f} sigma={r[3]:.2f}"
              f"  x={''.join(map(str,r[4]))} y={''.join(map(str,r[5]))}")
    print(f"\ntotal {time.time()-t0:.0f}s")

if __name__ == "__main__":
    main()
