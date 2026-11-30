#!/usr/bin/env python3
"""Experiments supporting the P vs NP attempt document.

1. Exact minimal NAND *formula* size for EVERY Boolean function on n = 2, 3 vars
   (inputs and constants are free; internal nodes are NAND gates).
2. A concrete counting estimate: purely by counting circuits vs. functions,
   how large must circuits be for SOME n-variable function to be hard?
"""
import math
from collections import defaultdict


def nand_formula_costs(n):
    """Minimal NAND-formula size for every Boolean function on n variables.

    A 'formula' is a tree: leaves are the n variables and constants 0/1
    (free), every internal node is NAND of its two children.  The size of a
    formula is its number of NAND gates.  cost[f] = minimal size over all
    formulas computing truth table f (an integer of 2**n bits).

    Level-by-level BFS: a function found at level c has minimal size c,
    because any size-c formula is NAND of two subformulas whose minimal
    sizes sum to c-1, and all smaller sizes are already final.
    """
    size = 1 << n
    mask = (1 << size) - 1

    def var(i):
        t = 0
        for j in range(size):
            if (j >> i) & 1:
                t |= 1 << j
        return t

    cost = {0: 0, mask: 0}
    for i in range(n):
        cost[var(i)] = 0

    by_cost = defaultdict(list)
    for f, c in cost.items():
        by_cost[c].append(f)

    total_funcs = 1 << size
    c = 1
    while len(cost) < total_funcs and c < 40:
        new = []
        for cg in range(0, c):
            ch = c - 1 - cg
            if ch < 0:
                continue
            for g in by_cost.get(cg, ()):
                for h in by_cost.get(ch, ()):
                    f = (~(g & h)) & mask
                    if f not in cost:
                        cost[f] = c
                        new.append(f)
        by_cost[c].extend(new)
        c += 1
    assert len(cost) == total_funcs, (len(cost), total_funcs)
    return cost, mask


def formula_experiment(n):
    cost, mask = nand_formula_costs(n)
    total_funcs = 1 << (1 << n)
    hist = {}
    for f, c in cost.items():
        hist[c] = hist.get(c, 0) + 1
    print(f"--- n = {n}: all {total_funcs} Boolean functions ---")
    print("minimal NAND-formula size -> number of functions")
    for c in sorted(hist):
        print(f"  size {c:2d}: {hist[c]:6d} functions")
    hardest = max(cost.values())
    n_hard = sum(1 for c in cost.values() if c == hardest)
    print(f"hardest functions need {hardest} NAND gates ({n_hard} of them)")
    print()
    return cost, hist, hardest


def log2_circuits_upper(n, s):
    """log2 of an upper bound on # circuits with exactly s NAND gates.

    A circuit: s gates; gate j (1..s) picks 2 wires among n inputs + 2
    constants + j-1 earlier gates -> <= (n+1+j)^2 choices; the output wire
    has <= (n+2+s) choices.  sum_{j=1..s} log2(n+1+j) in closed form via lgamma.
    """
    total = math.log2(s + n + 2)
    log2_sum = (math.lgamma(n + 2 + s) - math.lgamma(n + 2)) / math.log(2)
    total += 2 * log2_sum
    return total


def counting_experiment():
    print("--- counting: circuits vs. functions ---")
    print("If #(circuits of size <= s) < #(functions) = 2^(2^n), then SOME")
    print("n-variable Boolean function needs MORE than s gates.")
    print(f"{'n':>3} {'2^n (log2 #funcs)':>20} {'forced circuit lower bound':>30}")
    for n in [3, 4, 6, 8, 10, 16, 20, 30]:
        log2_funcs = 2 ** n
        lo, hi = 0, 2 ** n
        # largest s such that log2_circuits_upper(n, s) < log2_funcs
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if log2_circuits_upper(n, mid) < log2_funcs:
                lo = mid
            else:
                hi = mid - 1
        print(f"{n:>3} {log2_funcs:>20} {'some f needs >= ' + str(lo + 1) + ' gates':>30}")


if __name__ == "__main__":
    formula_experiment(2)
    formula_experiment(3)
    counting_experiment()
