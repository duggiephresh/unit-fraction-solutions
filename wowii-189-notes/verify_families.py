#!/usr/bin/env python3
"""Independent check of two graph families relevant to Written on the Wall II conjecture 189.

Conjecture 189 (Graffiti.pc): if G is connected, n > 1, and every vertex v has distEven(v) <= 1 + sigma(G)
(distEven(v) = number of vertices at even distance from v, v included; sigma = second-smallest degree), then G has a
Hamiltonian path.

None of these families is a counterexample to #189. F_L, E_m, P5, IICCII and CCICCI are traceable (every member
checked has a Hamiltonian path) and refute lemmas a uniform proof might rely on. D_2 is non-traceable and satisfies
max distEven = sigma + 3, one more than (H) allows, so #189 holds there with margin exactly 1. Requires networkx. Usage: python3 verify_families.py
"""
import itertools
import random
import networkx as nx


def blow_up(sizes, cliques, base_edges):
    G = nx.Graph()
    cls = {}
    for c, s in sizes.items():
        cls[c] = [f"{c}{i}" for i in range(s)]
        G.add_nodes_from(cls[c])
        if cliques.get(c, True):
            G.add_edges_from(itertools.combinations(cls[c], 2))
    for a, b in base_edges:
        G.add_edges_from((u, v) for u in cls[a] for v in cls[b])
    return G, cls


def family_F(L):
    """Branch A: clique blow-up of G?qtfo. A minimum cut with 3 components (refutes the 'two-sides' lemma)."""
    sizes = {"A": L - 12, "B": 4, "D": 2, "P": 6, "Q": 6, "x": 1, "y": 1, "Z": L - 4}
    E = [("A", "D"), ("A", "x"), ("A", "y"), ("A", "Z"), ("B", "D"), ("B", "Z"), ("D", "Z"),
         ("P", "x"), ("P", "y"), ("P", "Z"), ("Q", "x"), ("Q", "y"), ("Q", "Z")]
    G, cls = blow_up(sizes, {}, E)
    return G, cls, cls["x"] + cls["y"] + cls["Z"]


def family_E(m):
    """Branch E: C6 blow-up; both the closure and Chvatal-Erdos conditions fail (refutes 'closure or CE')."""
    names = ["V0", "V1", "V2", "V3", "V4", "V5"]
    sizes = dict(zip(names, [2, m, m, m, m - 1, m]))
    cliques = dict(zip(names, [False, True, False, True, True, True]))
    E = [(names[i], names[(i + 1) % 6]) for i in range(6)]
    G, cls = blow_up(sizes, cliques, E)
    return G, cls


def family_P5(T):
    """Clique blow-up of the path P5 with class sizes 2, T, 2, T, T-1 (refutes the (T2sigma) toughness lemma)."""
    names = ["C0", "C1", "C2", "C3", "C4"]
    sizes = dict(zip(names, [2, T, 2, T, T - 1]))
    G, cls = blow_up(sizes, {}, [(names[i], names[i + 1]) for i in range(4)])
    return G, cls, cls["C2"]


def family_IICCII(T):
    """Blow-up with classes I I C C I I (sizes 1, 2, 2T+3, 2T+3, 2T+3, 1); refutes the true-sigma2 toughness lemma."""
    names = ["c0", "c1", "c2", "c3", "c4", "c5"]
    sizes = dict(zip(names, [1, 2, 2 * T + 3, 2 * T + 3, 2 * T + 3, 1]))
    cliques = dict(zip(names, [False, False, True, True, False, False]))
    E = [(0, 1), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5), (2, 5), (3, 4)]
    return blow_up(sizes, cliques, [(names[a], names[b]) for a, b in E])


def family_CCICCI(T):
    """Blow-up with classes C C I C C I (sizes 3, T-1, T-1, 3, 3, 1); refutes the true-sigma2 lemma from T = 9."""
    names = ["c0", "c1", "c2", "c3", "c4", "c5"]
    sizes = dict(zip(names, [3, T - 1, T - 1, 3, 3, 1]))
    cliques = dict(zip(names, [True, True, False, True, True, False]))
    E = [(0, 2), (0, 4), (1, 2), (1, 3), (1, 4), (2, 4), (3, 5)]
    return blow_up(sizes, cliques, [(names[a], names[b]) for a, b in E])


def family_D2(sigma, a):
    """D_2(sigma, a) = K_sigma joined to ((sigma+1) K_1  plus  [K_2 'ports' with a pendant K_a]), sigma-1 <= a <= sigma+2.
    Removing the K_sigma leaves sigma+2 components, so G has no Hamiltonian path."""
    G = nx.complete_graph([f"S{i}" for i in range(sigma)])
    S = list(G)
    single = [f"s{i}" for i in range(sigma + 1)]
    ports = ["p0", "p1"]
    inner = [f"k{i}" for i in range(a)]
    G.add_edges_from((u, v) for u in S for v in single + ports)
    G.add_edge("p0", "p1")
    G.add_edges_from(itertools.combinations(inner, 2))
    G.add_edges_from((u, v) for u in ports for v in inner)
    return G, S


def family_D(sigma, pi, a):
    """D_pi(sigma, a): K_sigma joined to (sigma+1) singletons and to a K_pi of 'ports'; a K_a joined to the ports only,
    sigma+1-pi <= a <= sigma+pi. kappa = pi, and removing the K_sigma leaves sigma+2 components (non-traceable)."""
    G = nx.complete_graph([f"S{i}" for i in range(sigma)])
    S = list(G)
    single = [f"s{i}" for i in range(sigma + 1)]
    ports = [f"p{i}" for i in range(pi)]
    inner = [f"k{i}" for i in range(a)]
    G.add_edges_from((u, v) for u in S for v in single + ports)
    G.add_edges_from(itertools.combinations(ports, 2))
    G.add_edges_from(itertools.combinations(inner, 2))
    G.add_edges_from((u, v) for u in ports for v in inner)
    return G, S


def family_B(sigma, t):
    """B(sigma, t): cliques S0 = K_sigma and S1 = K_t with no edges between them; 2 singletons joined to S0 and
    sigma + t singletons joined to S0 and S1. n = 2 sigma + 2 + 2t; removing S0 and S1 leaves sigma + t + 2 singletons."""
    S0 = [f"A{i}" for i in range(sigma)]
    S1 = [f"B{i}" for i in range(t)]
    G = nx.Graph()
    G.add_edges_from(itertools.combinations(S0, 2))
    G.add_edges_from(itertools.combinations(S1, 2))
    for i in range(2):
        G.add_edges_from((f"u{i}", v) for v in S0)
    for i in range(sigma + t):
        G.add_edges_from((f"w{i}", v) for v in S0 + S1)
    return G, S0 + S1


def sigma2(G):
    deg = dict(G.degree())
    return min(deg[u] + deg[v] for u, v in itertools.combinations(G, 2) if not G.has_edge(u, v))


def best_class_cut(G, cls):
    """Among cuts S that are unions of classes, the smallest (|S|+1)/c(G-S) with c >= 2. In G v K_1 the set S plus the
    apex leaves the same c components, so this ratio is an upper bound for the toughness of G v K_1."""
    from fractions import Fraction
    best = None
    keys = list(cls)
    for r in range(1, len(keys)):
        for sub in itertools.combinations(keys, r):
            S = [v for c in sub for v in cls[c]]
            R = G.copy()
            R.remove_nodes_from(S)
            c = nx.number_connected_components(R)
            if c >= 2:
                q = Fraction(len(S) + 1, c)
                if best is None or q < best[0]:
                    best = (q, len(S), c)
    return best


def basics(G):
    n = G.number_of_nodes()
    sig = sorted(d for _, d in G.degree())[1]
    D = dict(nx.all_pairs_shortest_path_length(G))
    max_even = max(sum(1 for u in D[v] if D[v][u] % 2 == 0) for v in G)
    return n, sig, max_even


def ham_path(G, tries=4000, seed=1):
    """Randomised greedy with Posa rotations. Returns a verified Hamiltonian path or None (None proves nothing)."""
    rng = random.Random(seed)
    nodes = list(G)
    n = len(nodes)
    for _ in range(tries):
        p = [rng.choice(nodes)]
        used = {p[0]}
        stall = 0
        while len(p) < n and stall < 200:
            cand = [w for w in G[p[-1]] if w not in used]
            if cand:
                w = min(cand, key=lambda w: sum(1 for z in G[w] if z not in used) + rng.random())
                p.append(w)
                used.add(w)
                stall = 0
            else:
                ends = [i for i, w in enumerate(p[:-2]) if w in G[p[-1]]]
                if not ends:
                    break
                i = rng.choice(ends)
                p = p[:i + 1] + p[i + 1:][::-1]
                stall += 1
        if len(p) == n and all(G.has_edge(p[i], p[i + 1]) for i in range(n - 1)):
            return p
    return None


def main():
    print("Family F_L (refutes: 'every minimum cut in the open region leaves exactly 2 components')")
    for L in (16, 20, 24):
        G, cls, S = family_F(L)
        n, sig, me = basics(G)
        R = G.copy()
        R.remove_nodes_from(S)
        k = nx.node_connectivity(G)
        comps = sorted(len(c) for c in nx.connected_components(R))
        tri = sum(nx.triangles(G).values()) > 0
        hp = ham_path(G) is not None
        print(f"  L={L}: n={n} sigma={sig} maxEven={me} (H)={me <= sig + 1} n>=2s+4={n >= 2 * sig + 4} "
              f"diam={nx.diameter(G)} kappa={k}=|S|={len(S)} triangle={tri} components(G-S)={comps} "
              f"Hamiltonian path found={hp}")
    print("Family E_m (refutes: '(H) => (n-1)-closure complete OR kappa >= alpha - 1')")
    for m in (3, 4, 6):
        G, cls = family_E(m)
        n, sig, me = basics(G)
        k = nx.node_connectivity(G)
        alpha = len(max(nx.find_cliques(nx.complement(G)), key=len))
        deg = dict(G.degree())
        best = max(deg[u] + deg[v] for u, v in itertools.combinations(G, 2) if not G.has_edge(u, v))
        V0, V1, V2, V3, V4, V5 = (cls[c] for c in ["V0", "V1", "V2", "V3", "V4", "V5"])
        alt = [x for pair in zip(V3, V2) for x in pair]
        path = V4 + alt + V1 + [V0[0]] + V5 + [V0[1]]
        ok = len(set(path)) == n and all(G.has_edge(path[i], path[i + 1]) for i in range(n - 1))
        print(f"  m={m}: n={n} sigma={sig} maxEven={me} (H)={me <= sig + 1} n>=2s+4={n >= 2 * sig + 4} "
              f"diam={nx.diameter(G)} kappa={k} alpha={alpha} kappa>=alpha-1={k >= alpha - 1} "
              f"max nonadjacent degree sum={best} < n-1={n - 1}: closure stuck={best < n - 1} "
              f"explicit Hamiltonian path valid={ok}")

    print("Family P5[2,T,2,T,T-1] (refutes (T2sigma): (|S|+1)(sigma+2) > c(n-sigma-1) for every cut S)")
    for T in (7, 8, 10):
        G, cls, S = family_P5(T)
        n, sig, me = basics(G)
        R = G.copy()
        R.remove_nodes_from(S)
        c = nx.number_connected_components(R)
        lhs, rhs = (len(S) + 1) * (sig + 2), c * (n - sig - 1)
        tri = sum(nx.triangles(G).values()) > 0
        print(f"  T={T}: n={n} sigma={sig} maxEven={me} (H)={me <= sig + 1} diam={nx.diameter(G)} "
              f"kappa={nx.node_connectivity(G)} triangle={tri} cut |S|={len(S)} c={c}: {lhs} > {rhs} is "
              f"{lhs > rhs} (slack {lhs - rhs}) Hamiltonian path found={ham_path(G) is not None}")
    print("Families IICCII, CCICCI (refute the true-sigma2 lemma tau(G v K1) > 2(n+1)/(sigma2+4) - 1)")
    from fractions import Fraction
    for name, fam, Ts in (("IICCII", family_IICCII, (6, 9)), ("CCICCI", family_CCICCI, (6, 8, 9))):
        for T in Ts:
            G, cls = fam(T)
            n, sig, me = basics(G)
            s2 = sigma2(G)
            q, sz, c = best_class_cut(G, cls)
            bound = Fraction(2 * (n + 1), s2 + 4) - 1
            print(f"  {name} T={T}: n={n} sigma={sig} sigma2={s2} maxEven={me} (H)={me <= sig + 1} "
                  f"diam={nx.diameter(G)} kappa={nx.node_connectivity(G)} best class cut |S|={sz} c={c}: "
                  f"tau(G v K1) <= {q}, lemma needs > {bound}, slack <= {q - bound} "
                  f"(lemma refuted={q <= bound}) Hamiltonian path found={ham_path(G) is not None}")
    print("Family D_2(sigma, a) (non-traceable, 2-connected, max distEven = sigma + 3, two above what (H) allows)")
    for sigma, a in ((6, 5), (6, 8), (7, 6), (9, 10)):
        G, S = family_D2(sigma, a)
        n, sig, me = basics(G)
        R = G.copy()
        R.remove_nodes_from(S)
        c = nx.number_connected_components(R)
        print(f"  sigma={sigma} a={a}: n={n} (3sigma+2..3sigma+5: {3 * sigma + 2 <= n <= 3 * sigma + 5}) "
              f"second-smallest degree={sig} kappa={nx.node_connectivity(G)} maxEven={me} = sigma+3: {me == sig + 3} "
              f"components of G - K_sigma={c} > |K_sigma|+1, so no Hamiltonian path: {c > len(S) + 1}")

    print("Families D_pi (pi = 3, 4) and B(sigma, t): the other constructions behind the extremal table (DEF = maxEven - sigma - 1)")
    for sigma, pi, a in ((6, 3, 8), (6, 4, 10), (8, 3, 11)):
        G, S = family_D(sigma, pi, a)
        n, sig, me = basics(G)
        R = G.copy()
        R.remove_nodes_from(S)
        c = nx.number_connected_components(R)
        print(f"  D_{pi}({sigma},{a}): n={n} e=n-2sigma={n - 2 * sig} kappa={nx.node_connectivity(G)} DEF={me - sig - 1} "
              f"non-traceable={c > len(S) + 1}")
    for sigma, t in ((6, 1), (6, 3), (8, 2)):
        G, S = family_B(sigma, t)
        n, sig, me = basics(G)
        R = G.copy()
        R.remove_nodes_from(S)
        c = nx.number_connected_components(R)
        print(f"  B({sigma},{t}): n={n} e=n-2sigma={n - 2 * sig} kappa={nx.node_connectivity(G)} DEF={me - sig - 1} "
              f"non-traceable={c > len(S) + 1}")


if __name__ == "__main__":
    main()
