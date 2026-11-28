#!/usr/bin/env python3
"""Independent exact verifier (imports no search code) for coprime-to-6 Znam / Giuga chains.

Chain file: "Q 1", "P0 x1 ... xm", then deviations D_0, ..., D_n (one per line), with D_n = 1.
Objects certified:
  Znam set  Z = P0 u {s_0..s_{n-1}},  s_j = (M_j + D_{j+1}) / D_j,  M_{j+1} = M_j s_j,  M_0 = prod P0.
  Since D_{j+1} = s_j D_j - M_j and D = M - A (A = sum M/x), D_n = 1 means sum_{x in Z} 1/x + 1/prod Z = 1.
  Giuga set G = Z u {M + d, M + e}, M = prod Z, d in {2,4}, d e = M^2 - 1  (identity (a-M)(b-M) = M^2-1
  <=> 1/a + 1/b - 1/(M a b) = 1/M, so sum_G 1/x - 1/prod G = 1).
Checks, all exact integer arithmetic with M_j carried modulo 24 * prod_{k>=j} D_k:
  seed: elements > 1, pairwise coprime, coprime to 6, D_0 = M_0 - A_0, D_j > 0;
  each step: D_j | M_j + D_{j+1}; gcd(D_{j+1}, M_j) = 1 (s_j coprime to all earlier terms); s_j > 1 (lower bound);
             s_j mod 2 != 0 and s_j mod 3 != 0  (from s_j mod 24);
  end: D_n = 1; properness of the last term: D_{n-1} != 1; properness of every other term x: x^2 < M,
       which holds when D_{n-1} < (M_0 / max P0)^2 (see report);
  Giuga extension: choose d from M mod 3, check M+d and M+e are coprime to 6 from M mod 24.
"""
import math
import sys


def load(fn):
    L = [l.split() for l in open(fn) if l.strip()]
    assert L[0] == ['Q', '1'] and L[1][0] == 'P0'
    return [int(t) for t in L[1][1:]], [int(l[0]) for l in L[2:]]


def verify(P0, Ds):
    assert all(x > 1 and x % 2 and x % 3 for x in P0), "seed term not coprime to 6"
    assert all(math.gcd(a, b) == 1 for i, a in enumerate(P0) for b in P0[i + 1:]), "seed not pairwise coprime"
    M0 = math.prod(P0)
    A0 = sum(M0 // x for x in P0)
    assert Ds[0] == M0 - A0, "D_0 mismatch"
    assert all(d > 0 for d in Ds) and Ds[-1] == 1, "deviations must be positive, last = 1"
    n = len(Ds) - 1
    suf = [1] * (n + 1)          # suf[j] = prod_{k=j}^{n} D_k  (D_n = 1)
    for j in range(n - 1, -1, -1):
        suf[j] = suf[j + 1] * Ds[j]
    R = M0 % (24 * suf[0])
    LB, CAP = M0, 10 ** 400
    res24 = [x % 24 for x in P0]
    for j in range(n):
        Dj, Dn = Ds[j], Ds[j + 1]
        mj, mn = 24 * suf[j], 24 * suf[j + 1]
        t = (R + Dn) % mj
        assert t % Dj == 0, f"integrality fails at step {j}"
        s = (t // Dj) % mn                        # s_j mod 24*suf[j+1]   (exact: mj/Dj = mn)
        assert s % 2 and s % 3, f"s_{j} not coprime to 6"
        Rn = R % mn
        assert math.gcd(Dn, Rn % Dn if Dn > 1 else 0) == 1, f"coprimality fails at step {j}"
        assert LB + Dn > Dj, f"cannot certify s_{j} > 1"
        LB = min(CAP, LB * max(2, (LB + Dn) // Dj))
        R = (Rn * s) % mn
        res24.append(s % 24)
    Mmod24 = R % 24                               # M = prod Z mod 24
    # cross-check of Lemma 1 (sum x = v - M mod 24 for Znam, v = 1) and of the residue bookkeeping
    assert sum(res24) % 24 == (1 - Mmod24) % 24, "Lemma 1 cross-check failed"
    assert math.prod(res24) % 24 == Mmod24
    b3 = sum(1 for r in res24 if r % 3 == 2); b4 = sum(1 for r in res24 if r % 4 == 3)
    print(f"  residue counts: #(x=2 mod 3) = {b3}, #(x=3 mod 4) = {b4}, N mod 4 = {len(res24) % 4}")
    assert Ds[n - 1] != 1, "last term improper"
    assert Ds[n - 1] < (M0 // max(P0)) ** 2, "cannot certify properness of non-last terms"
    # Giuga extension
    assert Mmod24 % 2 and Mmod24 % 3
    d = 2 if Mmod24 % 3 == 2 else 4
    e_mod = None
    # e = (M^2-1)/d mod 6 needs (M^2-1) mod 6d; 6d | 24 so M mod 24 suffices
    e_mod = ((Mmod24 * Mmod24 - 1) % 24) // d % 6
    a_mod, b_mod = (Mmod24 + d) % 6, (Mmod24 + e_mod) % 6
    assert a_mod in (1, 5) and b_mod in (1, 5), "Giuga extension not coprime to 6"
    return len(P0) + n, Mmod24, d


if __name__ == '__main__':
    P0, Ds = load(sys.argv[1])
    N, m24, d = verify(P0, Ds)
    print(f"{sys.argv[1]}: VERIFIED. Znam solution, all {N} terms coprime to 6 (seed {len(P0)}, steps {len(Ds)-1});"
          f" prod mod 24 = {m24}; Giuga sequence of {N+2} terms coprime to 6 via d = {d}.")
