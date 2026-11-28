# Independent exact verifier (does not import any search code).
# Chain file: "Q 1", "P0 x1 ... xm", then deviations D_0 ... D_n, -1 (one per line).
# Sequence encoded: S = P0 U {s_0..s_{n-1}} U {s_n}, s_j = (M_j + D_{j+1})/D_j, M_{j+1} = M_j s_j,
# with D_0 = M_0 - sum M_0/x (value-1 deviation) and last D_{n+1} = -1, s_n = (M_n + 1)/D_n... general formula.
# Checks (exact integer arithmetic, residues mod prod_{k>=j} D_k):
#  - seed pairwise coprime, elements > 1, D_0 = M_0 - A_0 computed from the seed, all D_j > 0 for j<=n;
#  - D_j | M_j + D_{j+1} (integrality), gcd(D_{j+1}, M_j) = 1 (coprimality of s_j with all earlier elements);
#  - s_j >= 2 via M_j >= D_j (lower bound tracked exactly with a cap);
#  - last deviation is -1  =>  sum 1/x - 1/prod x = 1.
# The swap: run with --seed to replace the chain's P0 by another seed; the script requires that the new seed has
# the same M_0 and D_0, then the identical deviation list certifies the second sequence.
import sys, math
def load(fn):
    L = [l.split() for l in open(fn) if l.strip()]
    assert L[0] == ['Q', '1'] and L[1][0] == 'P0'
    return [int(t) for t in L[1][1:]], [int(l[0]) for l in L[2:]]
def verify(P0, Ds):
    assert all(x > 1 for x in P0)
    assert all(math.gcd(a, b) == 1 for i, a in enumerate(P0) for b in P0[i+1:]), "seed not pairwise coprime"
    M0 = math.prod(P0); A0 = sum(M0 // x for x in P0)
    assert Ds[0] == M0 - A0, "D_0 mismatch"
    assert Ds[-1] == -1 and all(d > 0 for d in Ds[:-1])
    n = len(Ds) - 1   # number of added elements (steps incl. the final one)
    # modulus m_j = prod_{k=j}^{n} |D_k| (D_{n+1} = -1 contributes 1)
    suf = [1] * (n + 2)
    for j in range(n, -1, -1): suf[j] = suf[j + 1] * Ds[j]
    R = M0 % suf[0]; LB = M0; CAP = 10**400
    for j in range(n):
        Dj, Dn = Ds[j], Ds[j + 1]
        mj, mn = suf[j], suf[j + 1]
        t = (R + Dn) % mj
        assert t % Dj == 0, f"integrality fails at step {j}"
        s_mod = (t // Dj) % mn                    # s_j mod m_{j+1}
        Rn = R % mn
        if Dn > 0:
            assert math.gcd(Dn, Rn % Dn) == 1, f"coprimality fails at step {j}"
        else:
            assert Dn == -1
        assert LB + Dn > Dj, f"cannot certify s_{j} >= 2"   # M_j + D_{j+1} > D_j  <=>  s_j > 1
        LB = min(CAP, LB * max(2, (LB + max(Dn, 0)) // Dj))  # s_j = (M_j + D_{j+1})/D_j >= (LB + D_{j+1})/D_j, and s_j >= 2
        R = (Rn * s_mod) % mn
    return len(P0) + n, M0, Ds[0]
if __name__ == '__main__':
    fn = sys.argv[1]; P0, Ds = load(fn)
    lenS, M0, D0 = verify(P0, Ds)
    print("chain", fn, ": sequence S verified; |S| =", lenS, "; steps", len(Ds) - 1)
    if len(sys.argv) > 2:
        B = [int(t) for t in sys.argv[2].split(',')]; B2 = [int(t) for t in sys.argv[3].split(',')]
        assert all(b in P0 for b in B)
        P0b = [x for x in P0 if x not in B] + B2
        assert math.prod(P0b) == M0
        lenS2, M0b, D0b = verify(P0b, Ds)
        assert (M0b, D0b) == (M0, D0) and sorted(P0b) != sorted(P0)
        print("swap", B, "->", B2, ": sequence S' verified; |S'| =", lenS2, "; same M_0, D_0, deviation list => same product, value 1 both")
