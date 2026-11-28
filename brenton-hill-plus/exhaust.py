#!/usr/bin/env python3
"""Exhaustive: all pairwise coprime sets x_1<...<x_k (all >=2), k<=KMAX, with sum 1/x + 1/prod = 1.
DFS over the first k-1 elements (increasing); the last is forced: D'=1 => s=(M+1)/D.  Prints members covered."""
import sys, math
from fractions import Fraction
KMAX = int(sys.argv[1])
sols = []


def dfs(el, M, A, k):
    # state: M=prod, A=M*sum 1/x ; D=M-A ; need k-1 elems then last.
    j = len(el)
    D = M - A
    if j == k - 1:
        if j == 0:
            return
        if D > 0 and (M + 1) % D == 0:
            s = (M + 1) // D
            if s > (el[-1]) and all(math.gcd(s, x) == 1 for x in el):
                sols.append(el + [s])
        return
    lo = el[-1] + 1 if el else 2
    rem = k - j  # elements still to place
    # remaining sum needed: R=D/M (minus 1/prod tiny). x_next <= rem/R roughly -> x <= rem*M/D (+1 slack)
    if D <= 0:
        return
    hi = (rem * M) // D + 2
    for x in range(lo, hi + 1):
        if any(math.gcd(x, y) != 1 for y in el):
            continue
        dfs(el + [x], M * x, A * x + M, k)


for k in range(2, KMAX + 1):
    dfs([], 1, 0, k)
by = {}
for s in sols:
    for x in s:
        by.setdefault(x, []).append(s)
print("solutions:", len(sols), " by size:", {k: sum(1 for s in sols if len(s) == k) for k in range(2, KMAX + 1)})
for n in range(2, 61):
    if n in by:
        print(n, "covered, smallest-terms example:", min(by[n], key=len)[:8] if min(by[n], key=len)[-1] < 10**9 else "(large)")
    else:
        print(n, "not in any solution with <=", KMAX, "terms")
