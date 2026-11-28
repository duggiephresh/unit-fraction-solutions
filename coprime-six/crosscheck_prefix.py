#!/usr/bin/env python3
"""Definition-level cross-check of the first K steps of a chain: builds the actual integers s_j and checks
M_j - sum M_j/x = D_j directly, gcd(x,6)=1, pairwise coprimality (via M_j - A_j recomputed from scratch)."""
import sys, math
sys.set_int_max_str_digits(0)
L = [l.split() for l in open(sys.argv[1]) if l.strip()]
P = [int(t) for t in L[1][1:]]; Ds = [int(l[0]) for l in L[2:]]; K = int(sys.argv[2])
X = list(P)
for j in range(K):
    M = math.prod(X); A = sum(M // x for x in X)
    assert M - A == Ds[j], j
    assert (M + Ds[j + 1]) % Ds[j] == 0; s = (M + Ds[j + 1]) // Ds[j]
    assert s > 1 and s % 2 and s % 3 and math.gcd(s, M) == 1
    X.append(s)
M = math.prod(X); assert M - sum(M // x for x in X) == Ds[K]
print(f"prefix of {K} steps verified at definition level; largest term has {len(str(max(X)))} digits")
