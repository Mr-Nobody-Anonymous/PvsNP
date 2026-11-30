#!/usr/bin/env python3
"""
Experiment A — direct search for chain-rule counterexamples for time-bounded
Kolmogorov complexity Kt (the mini-problem C3 of p-vs-np-roadmap.md).

Machine: a tiny register/tape VM with 10 instructions, executed with a step
budget.  Programs are enumerated exhaustively up to length 5.

  Ops: W0 W1 (write), L R (move), F (flip), E (emit 1 bit), E2 (emit 2 bits),
       RPT2 (do previous op 2 more times), REP1 / REP0 (do previous op while
       the bit under the head equals 1 / 0, up to 8 repeats).

Costs measured for every output string s produced:
  Kt_hat(s)   = min over programs of  |p| + ceil(log2(steps+1))   (Levin-style)
  K_hat(s)    = min over programs of  |p|                          (plain-style)

Chain-rule gap for a pair (x, y), with x*y the concatenation:
  Delta(x,y) = [Kt(x|y) + Kt(y)] - Kt(x*y)
  (positive values = DECOMPOSITION failure = the kind of counterexample that,
   amplified, would prove P != NP via Kabanets-Kolokolova + magnification)

Theory baseline: for plain K, Delta <= O(log |xy|);  for Kt the time overhead
log(t) can open the gap further.  We measure both.
"""
import math
import time
from itertools import product

W0, W1, L, R, F, E, E2, RPT2, REP1, REP0 = range(10)
OPN = "W0 W1 L R F E E2 RPT2 REP1 REP0".split()
TAPE = 16
MAXLEN = 5
MAXSTEPS = 200
OUTCAP = 10


def run(prog, y=None):
    tape = [0] * TAPE
    if y:
        for i, b in enumerate(y):
            tape[i] = b
    head = 0
    out = []
    steps = 0
    last = None

    def do(op):
        nonlocal head
        if op == W0:
            tape[head] = 0
        elif op == W1:
            tape[head] = 1
        elif op == L:
            head = max(0, head - 1)
        elif op == R:
            head = min(TAPE - 1, head + 1)
        elif op == F:
            tape[head] ^= 1
        elif op == E:
            out.append(tape[head])
        elif op == E2:
            out.append(tape[head])
            out.append(tape[min(TAPE - 1, head + 1)])
            head = min(TAPE - 1, head + 2)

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
                if cond is not None and tape[head] != cond:
                    break
                do(last)
                steps += 1
        else:
            do(op)
            steps += 1
            last = op
    return tuple(out), steps


def build_table(y=None):
    """min cost per exact output string, over all programs of length <= MAXLEN."""
    best_t = {}
    best_p = {}
    for Lp in range(1, MAXLEN + 1):
        for prog in product(range(10), repeat=Lp):
            out, steps = run(prog, y)
            if not out or len(out) > OUTCAP:
                continue
            ct = Lp + math.ceil(math.log2(steps + 1))
            cp = Lp
            if ct < best_t.get(out, 999):
                best_t[out] = ct
            if cp < best_p.get(out, 999):
                best_p[out] = cp
    return best_t, best_p


def bits(s):
    return tuple(int(c) for c in s)


def main():
    t0 = time.time()
    print("=== Experiment A: chain-rule gap search for Kt (toy VM) ===")
    print(f"programs enumerated per run: sum 10^L, L<= {MAXLEN}")

    # 1. unconditional tables
    Kt, Kp = build_table(None)
    print(f"unconditional: {len(Kt)} distinct output strings; "
          f"time {time.time()-t0:.1f}s")

    # 2. conditional tables for every y with |y| <= 4
    ys = [bits(f"{i:0{w}b}") for w in range(1, 5) for i in range(2 ** w)]
    Kt_cond, Kp_cond = {}, {}
    for y in ys:
        a, b = build_table(y)
        Kt_cond[y], Kp_cond[y] = a, b
    print(f"conditional tables: {len(ys)} runs; time {time.time()-t0:.1f}s")

    # 3. gaps
    rows_t, rows_p, n_inf = [], [], 0
    for y in ys:
        for w in range(1, 5):
            for i in range(2 ** w):
                x = bits(f"{i:0{w}b}")
                xy = x + y
                kt_xy = Kt.get(xy)
                kt_y = Kt.get(y)
                kt_x_y = Kt_cond[y].get(x)
                if kt_xy is None or kt_y is None or kt_x_y is None:
                    n_inf += 1
                    continue
                dt = kt_x_y + kt_y - kt_xy
                dp = (Kp_cond[y].get(x, 999) + Kp.get(y, 999) - Kp.get(xy, 999))
                rows_t.append((dt, x, y, kt_x_y, kt_y, kt_xy))
                rows_p.append((dp, x, y))

    rows_t.sort(reverse=True)
    rows_p.sort(reverse=True)
    n = len(rows_t)
    print(f"\npairs measured: {n}   (skipped, some cost = inf: {n_inf})")
    print(f"max Delta_Kt   = {rows_t[0][0]}   (Kt(x|y)+Kt(y)-Kt(xy))")
    print(f"max Delta_plain= {rows_p[0][0]}")
    avg_t = sum(r[0] for r in rows_t) / n
    avg_p = sum(r[0] for r in rows_p) / n
    print(f"avg Delta_Kt   = {avg_t:.2f}    avg Delta_plain = {avg_p:.2f}")
    print(f"theoretical plain-K allowance: ~2*ceil(log2|xy|)+O(1) <= 8-ish")

    print("\ntop 10 Kt gaps  (Delta, x, y, Kt(x|y), Kt(y), Kt(xy)):")
    for r in rows_t[:10]:
        print(f"  {r[0]:3d}  x={''.join(map(str,r[1]))} y={''.join(map(str,r[2]))}"
              f"  ({r[3]},{r[4]},{r[5]})")
    print("\ntop 10 plain gaps:")
    for r in rows_p[:10]:
        print(f"  {r[0]:3d}  x={''.join(map(str,r[1]))} y={''.join(map(str,r[2]))}")

    # distribution of Delta_Kt
    dist = {}
    for r in rows_t:
        dist[r[0]] = dist.get(r[0], 0) + 1
    print("\nDelta_Kt distribution:", dict(sorted(dist.items())))

    # structured pairs (IV.1 candidate style: y structured, x a short code)
    print("\nstructured probes:")
    probes = [("0001", "0101"), ("1111", "0000"), ("1010", "0101"),
              ("0011", "1111"), ("0000", "1010")]
    for xs, ys_ in probes:
        x, y = bits(xs), bits(ys_)
        xy = x + y
        kt_xy, kt_y, kt_x_y = Kt.get(xy), Kt.get(y), Kt_cond.get(y, {}).get(x)
        if None in (kt_xy, kt_y, kt_x_y):
            print(f"  x={xs} y={ys_}: incomplete (inf)")
            continue
        print(f"  x={xs} y={ys_}: Delta_Kt = {kt_x_y + kt_y - kt_xy}"
              f"  ({kt_x_y},{kt_y},{kt_xy})")

    print(f"\ntotal time {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
