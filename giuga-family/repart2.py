# Equal-sum repartitions avoiding forbidden primes (search helper used to find the swap blocks).
# usage: repart2.py k AMAX forbidden_primes(comma) [equal_size 0/1]
import sys, math
from fractions import Fraction as F
k = int(sys.argv[1]); AMAX = int(sys.argv[2])
forb = [int(t) for t in sys.argv[3].split(',') if t]
eqsize = len(sys.argv) > 4 and sys.argv[4] == '1'
def ok(x): return all(x % p for p in forb)
def set_partitions(lst):
    if not lst: yield []; return
    first, rest = lst[0], lst[1:]
    for p in set_partitions(rest):
        yield [[first]] + p
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i+1:]
parts = [tuple(sorted(tuple(sorted(b)) for b in p)) for p in set_partitions(list(range(k)))]
L = k - 1
found = set()
allowed = [x for x in range(2, AMAX + 1) if ok(x)]
def cop_sets(m, idx, cur):
    if m == 0: yield list(cur); return
    for j in range(idx, len(allowed)):
        x = allowed[j]
        if all(math.gcd(x, y) == 1 for y in cur):
            cur.append(x); yield from cop_sets(m - 1, j + 1, cur); cur.pop()
for atoms in cop_sets(L, 0, []):
    abs_ = []
    for p in parts:
        al = F(0); be = F(0)
        for b in p:
            pr = 1
            for i in b:
                if i != L: pr *= atoms[i]
            if L in b: be += F(1, pr)
            else: al += F(1, pr)
        abs_.append((al, be))
    for i in range(len(parts)):
        for j in range(i + 1, len(parts)):
            if eqsize and len(parts[i]) != len(parts[j]): continue
            (a1, b1), (a2, b2) = abs_[i], abs_[j]
            if a1 == a2: continue
            x = (b1 - b2) / (a2 - a1)
            if x.denominator != 1 or x <= 1: continue
            x = int(x)
            if not ok(x) or any(math.gcd(x, y) != 1 for y in atoms): continue
            A = atoms + [x]
            B1 = tuple(sorted(math.prod(A[t] for t in b) for b in parts[i]))
            B2 = tuple(sorted(math.prod(A[t] for t in b) for b in parts[j]))
            c1 = [b for b in B1 if b not in B2]; c2 = [b for b in B2 if b not in B1]
            if not c1: continue
            key = (tuple(sorted(c1)), tuple(sorted(c2))); key = min(key, key[::-1])
            if key in found: continue
            assert sum(F(1, b) for b in key[0]) == sum(F(1, b) for b in key[1]) and math.prod(key[0]) == math.prod(key[1])
            found.add(key)
out = sorted(found, key=lambda kk: (max(kk[0] + kk[1]), kk))
print("k", k, "AMAX", AMAX, "forb", forb, "eqsize", eqsize, "found", len(out))
for a, b in out[:int(sys.argv[5]) if len(sys.argv)>5 else 60]:
    print(max(a + b), len(a), len(b), a, b, float(sum(F(1, t) for t in a)))
