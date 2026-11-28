# Verify all 2^r block choices of a chain file. For each choice b, the seed is P0 with block A_i replaced by
# B_i when b_i = 1; checks (via verify_pair.verify, which recomputes M_0, D_0 from the seed and checks the whole
# chain) that every seed passes, all share (M_0, D_0), seeds are pairwise distinct as sets, and writes one chain
# file per choice.
import sys, math, itertools, importlib.util
spec = importlib.util.spec_from_file_location("vp", sys.argv[1]); vp = importlib.util.module_from_spec(spec); spec.loader.exec_module(vp)
fn = sys.argv[2]
blocks = [([int(t) for t in a.split(',')], [int(t) for t in b.split(',')]) for a, b in (x.split('/') for x in sys.argv[3:])]
P0, Ds = vp.load(fn)
for A, B in blocks:
    assert all(a in P0 for a in A) and math.prod(A) == math.prod(B) and len(A) == len(B)
    assert sum(1/x for x in A) - sum(1/x for x in B) < 1e-12
res = set(); seeds = []
for bits in itertools.product([0, 1], repeat=len(blocks)):
    S = list(P0)
    for (A, B), bit in zip(blocks, bits):
        if bit: S = [x for x in S if x not in A] + B
    n, M0, D0 = vp.verify(S, Ds)
    res.add((M0, D0, n)); seeds.append(frozenset(S))
    out = fn.replace('.txt', '_' + ''.join(map(str, bits)) + '.txt')
    with open(out, 'w') as f:
        f.write('Q 1\nP0 ' + ' '.join(map(str, S)) + '\n' + '\n'.join(map(str, Ds)) + '\n')
    print(bits, "verified |S| =", n, "file", out)
assert len(res) == 1 and len(set(seeds)) == len(seeds)
print("ALL", len(seeds), "seeds verified; common M_0 digits", len(str(M0)), "D_0 =", D0, "|S| =", n)
