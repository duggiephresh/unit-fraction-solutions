#!/usr/bin/env python3
"""Independent chain-level verifier for '+' solutions: pairwise coprime integers >=2 containing n with
sum 1/x + 1/prod x = 1.  Chain file: 'Q 1', 'P0 a b c...', D_0..D_last, '-1'.
Verifies the chain up to the first state with D=1.
State (M,D): M=prod, D=M(1-sum1/x). Step: s=(M+D')/D integer >1, gcd(D',M)=1 => s coprime to M; D'=sD-M.
M is tracked mod R_j=prod_{i>=j} D_i (exact bignum only for the tiny explicit cases)."""
import sys, math, json
from fractions import Fraction
sys.set_int_max_str_digits(0)
CAP = 10**400


def prod(xs):
    r = 1
    for x in xs:
        r *= x
    return r


def verify(path):
    L = [l.strip() for l in open(path) if l.strip()]
    assert L[0] == "Q 1" and L[1].startswith("P0 ") and L[-1] == "-1", "format"
    p0 = [int(t) for t in L[1].split()[1:]]
    ds = [int(x) for x in L[2:-1]]
    n = p0[0]
    assert all(x >= 2 for x in p0)
    for i in range(len(p0)):
        for j in range(i + 1, len(p0)):
            assert math.gcd(p0[i], p0[j]) == 1, "P0 coprime"
    M0 = prod(p0)
    D0 = M0 - sum(M0 // x for x in p0)
    assert D0 == ds[0] and D0 > 0, "D0"
    k = next((i for i, d in enumerate(ds) if d == 1), None)
    if k is None:
        return None
    ds = ds[:k + 1]
    R = prod(ds)
    M = M0 % R
    lb = min(CAP, M0)
    for j in range(k):
        d, dp = ds[j], ds[j + 1]
        assert dp > 0
        Rold = R          # = prod_{i>=j} D_i ; M known mod Rold
        R //= d           # = prod_{i>=j+1} D_i
        assert (M + dp) % d == 0, "integrality"
        s = ((M + dp) % Rold) // d      # s mod R
        assert math.gcd(M % dp, dp) == 1, "coprimality of s with earlier terms"
        sl = (lb + dp) // d              # lower bound for s (exact while lb < CAP)
        assert sl >= 2 or lb >= CAP, "s>1"
        if lb >= CAP:
            assert True
        M = (M % R) * (s % R) % R
        lb = min(CAP, lb * sl)
    res = dict(n=n, p0=len(p0), steps=k, terms=len(p0) + k, explicit=False)
    if k <= 6 and lb < 10**80:
        el = list(p0)
        Mx, Dx = M0, D0
        for dp in ds[1:]:
            assert (Mx + dp) % Dx == 0
            s = (Mx + dp) // Dx
            assert s > 1
            assert all(math.gcd(s, x) == 1 for x in el)
            el.append(s)
            Mx *= s
            Dx = Mx - sum(Mx // x for x in el)
            assert Dx == dp
        assert sum(Fraction(1, x) for x in el) + Fraction(1, prod(el)) == 1 and n in el
        res['explicit'] = True
        res['elements'] = el if len(el) <= 12 else None
    return res


if __name__ == "__main__":
    out = {}
    for f in sys.argv[1:]:
        r = verify(f)
        if r:
            out[f] = r
    print(json.dumps(out))
