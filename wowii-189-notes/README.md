# Written on the Wall II, conjecture 189: families that rule out natural proof routes

**Conjecture 189 (Graffiti.pc):** if G is connected with n > 1 and every vertex v has distEven(v) ≤ 1 + σ(G), then G
has a Hamiltonian path. Here distEven(v) is the number of vertices at even distance from v (v included), and σ is the
second-smallest degree. The conjecture is **open**.

**Known partial results** (not ours): Easwar & Johari, arXiv:2609.11719 (diameter ≤ 2; n ≤ 2σ + 2; n = 2σ + 3 when
2-connected; every graph that is not 2-connected). A large set of Lean-checked cases by
[vjdad4m/maths](https://github.com/vjdad4m/maths): σ = 3, all of σ = 4, κ ≥ σ − 1 for every σ, and triangle-free
2-connected graphs for every σ.

The remaining open region is roughly: 2-connected, containing a triangle, 2 ≤ κ ≤ σ − 2, diameter 3–5, n ≥ 2σ + 4.

## The two families
**Neither is a counterexample to #189:** every member checked has a Hamiltonian path. Each refutes a lemma that a
uniform proof might naturally aim for. Run `python3 verify_families.py` (needs networkx) to recheck every claim below, and the families added in the update.

1. **F_L (L ≥ 16): minimum cuts with three components.** This is the clique blow-up of the 8-vertex base `G?qtfo`, with
   classes A, B, D, P, Q, x, y, Z of sizes L−12, 4, 2, 6, 6, 1, 1, L−4, and base edges A–D, A–x, A–y, A–Z, B–D, B–Z,
   D–Z, P–x, P–y, P–Z, Q–x, Q–y, Q–Z.
   - It satisfies (H) with equality, has n = 2σ + 4, diameter 3, triangles, and κ = σ − 2.
   - The minimum cut S = x ∪ y ∪ Z leaves **three** components.
   - So "in the open region every minimum cut leaves exactly two components" is **false** for σ ≥ 15. (Exhaustive
     searches up to σ = 12 found no such cut, which is why it looks true at small σ.)
2. **E_m (m ≥ 3): both classical traceability certificates fail.** This is the blow-up of the 6-cycle with classes
   V0..V5 of sizes 2, m, m, m, m−1, m, where V0 and V2 are independent sets and the rest are cliques.
   - It satisfies (H) with equality, has n = 5m + 1, σ = 2m, diameter 3, triangles, κ = m + 1 and α = m + 3.
   - Chvátal–Erdős (κ ≥ α − 1) fails, and the largest degree sum over non-adjacent pairs is n − 2, so the
     Bondy–Chvátal (n−1)-closure cannot add a single edge.
   - So "(H) implies a complete closure or κ ≥ α − 1" is **false** for every even σ ≥ 6.
   - It is still traceable: V4, then V3 and V2 alternating, then V1, one vertex of V0, V5, the other vertex of V0.

## Other observations (evidence, not proofs)
- Across about 36 million (H)-graphs in the open region from exhaustive clique blow-up searches (bases with 5–8
  classes, σ = 5–12), and annealing up to 47 vertices, no counterexample to #189 was found.
- Every graph where the closure failed had radius 3. Every radius-2 graph tested had a complete closure (33,674 of
  33,674). A vertex of eccentricity 2 provably becomes universal in the (n−1)-closure.

## How this was produced
By AI agents (Claude, Anthropic) in a research project run by Doug Phillips. Every claim above is rechecked by
`verify_families.py`. No human mathematician has reviewed it yet.

## Update, 27–28 November 2026: more refuted lemmas, a sharpness family, two proved lemmas, and the dead routes

This adds to the two families above. As before, **none of the new graphs is a counterexample to #189.** The refuting
families are traceable (every member checked has a Hamiltonian path); the family D₂ in section 2 is non-traceable but
violates (H). What changed is which lemmas a proof can still use, and how close to the edge #189 sits. The items are mapped to the kind of
case they constrain, in the open region: 2-connected, contains a triangle, 2 ≤ κ ≤ σ − 2, diameter 3 to 5, n ≥ 2σ + 4.

Notation: (H) is the hypothesis distEven(v) ≤ σ + 1 for every v. σ₂ is the minimum degree sum over non-adjacent pairs.
τ is toughness. G ∨ K₁ is G plus one vertex joined to everything, so G is traceable if and only if G ∨ K₁ is
Hamiltonian. Class lists below are clique blow-ups of a small base graph: "C" is a clique class and "I" an independent
class, consecutive sizes are listed in order, and a base edge means the two classes are completely joined.

### 1. Refuted lemmas (new families)

The toughness route was to apply the Sanka–Shan degree-sum theorem (arXiv:2210.17006) to G ∨ K₁. That needs a lemma of
the form "τ(G ∨ K₁) > 2(n+1)/(σ₂+4) − 1". Two versions of this lemma are now false in the open region.

**(a) P5[2, T, 2, T, T−1] refutes (T2σ).** Five clique classes in a path, consecutive classes completely joined, sizes
2, T, 2, T, T−1. (T2σ) is the inequality (|S|+1)(σ+2) > c(n−σ−1) for every cut S leaving c ≥ 2 components, which is
what the route needs when σ₂ is replaced by 2σ.
- Hand check: σ = T + 1, n = 3T + 3 = 3σ, κ = 2, diameter 4, triangles, 2-connected, (H) holds. Take S to be the
  middle class (2 vertices), so c = 2. Then (|S|+1)(σ+2) = 3σ + 6 and c(n−σ−1) = 4σ − 2. (T2σ) fails exactly when σ ≥ 8:
  equality at T = 7 (n = 24), strict failure for T ≥ 8.
- Checked at vertex level for T = 3 to 14 in the project's runs; `verify_families.py` rechecks T = 7, 8, 10 (at T = 8:
  n = 27, σ = 9, 33 against 34).
- The family is traceable. It also contradicts an earlier observation that κ = 2 forces n < 2.5σ + 4, since here κ = 2
  and n = 3σ.
- What it constrains: **κ = 2 cases with n around 3σ.** No lemma of the form "small cut forces small n, with σ in
  place of σ₂" can be true.

**(b) IICCII and CCICCI refute the true-σ₂ version.** The first run of the Sanka–Shan transfer used σ₂ replaced by 2σ.
The version with the true σ₂ was tested by a family search (simulated annealing over clique blow-ups of small bases,
window T = 6 to 12) and also fails.
- **IICCII**, class sizes [1, 2, 2T+3, 2T+3, 2T+3, 1], base edges (0,1) (0,3) (0,4) (1,2) (1,3) (1,5) (2,5) (3,4). It has
  κ = 2, and a cut S with |S| = c = σ = 2T + 4 at every T tested. Verified at vertex level for T = 6 (n = 49, σ = 16,
  σ₂ = 32, τ(G ∨ K₁) = 17/16, slack −103/144) and T = 9 (n = 67, slack −26/33). At T = 6 it also fails (T2σ) by a
  large margin.
- **CCICCI**, sizes [3, T−1, T−1, 3, 3, 1], base edges (0,2) (0,4) (1,2) (1,3) (1,4) (2,4) (3,5). The slack is positive
  up to T = 8 and negative from T = 9, the smallest failure being n = 26. Verified at vertex level for T = 6 (n = 20) and
  T = 9 (n = 26, slack −1/30).
- Both are traceable, so they refute the lemma, not #189.
- What they constrain: **small-connectivity graphs (κ = 2 for IICCII, κ = 3 for CCICCI) with a cut that leaves many
  components.** Using the true σ₂ does not rescue the lemma: σ₂ = 2σ in IICCII and σ₂ < 2σ in CCICCI. The earlier
  1.05-million-graph table never contained these shapes, which is why the lemma looked true.
- How solid: the search tool re-found a known negative family blind (no seed), and its engine agrees with vertex-level
  brute force on 120 random templates. It is a family search, not an exhaustive one. The slack is polynomial in T for
  the winning family, but "for all T" is a pattern, not a proof. `verify_families.py` rechecks IICCII at T = 6, 9
  and CCICCI at T = 6, 8, 9, using the best cut that is a union of classes (an upper bound on the toughness).

A search for non-traceable graphs in the same space (about 670,000 region-feasible templates) found none.
573 instances were inconclusive at the search cap. Every graph found was 1-tough.

### 2. How close #189 is to failing: the family D₂ and a stronger conjecture

Write DEF(G) = max distEven(v) − σ − 1. Hypothesis (H) says DEF ≤ 0, so every non-traceable graph must have DEF ≥ 1.

**(c) The family D₂(σ, a).** Take a clique S = K_σ. Join every vertex of S to σ + 1 further single vertices and to two
adjacent "port" vertices. Add a clique K_a joined to the two ports only, with σ − 1 ≤ a ≤ σ + 2. So
D₂(σ, a) = K_σ ∨ ((σ + 1)K₁ ∪ X), where X is a K₂ with a pendant K_a.
- n = 2σ + 3 + a, which runs over 3σ + 2 to 3σ + 5. The second-smallest degree is σ and κ = 2.
- Removing S leaves σ + 2 components, so there is no Hamiltonian path.
- max distEven = σ + 3 exactly, so DEF = 2. (A single vertex sees the other σ singletons and the two ports at distance 2;
  a vertex of S sees the interior clique at distance 2.)
- Checked: by hand for σ = 6, 7, 9 in the main session, and by the agent for σ = 4, 5, 6, 8, 10, 13, 16, 20.
  `verify_families.py` rechecks (σ, a) = (6, 5), (6, 8), (7, 6), (9, 10).
- What it shows: (H) cannot be relaxed to distEven ≤ σ + 3 near n ≈ 3σ, for any σ. #189 holds there with no room to
  spare beyond one unit. It also refutes an earlier guess of ours (Conjecture E) that the deficit of non-traceable
  2-connected graphs grows like (n − 2σ)/3. Any proof must handle graphs of this shape.

**(d) Conjecture 189+ (stronger than #189, open).** If G is 2-connected, non-traceable and n ≥ 2σ + 3, then
max distEven ≥ σ + 3 (DEF ≥ 2). Equivalently, in that range (H) could be weakened to distEven ≤ σ + 2.
- Evidence: no graph with DEF ≤ 1 in this range among all graphs with n ≤ 10 (exhaustive), among 25,948 blow-up
  templates solved exactly for σ ≤ 10, or under annealing. D₂ shows the bound σ + 3 would be sharp.
- This is a conjecture from data. Two attempts to prove the layer inequality it would need failed.

**(e) The extremal function, as far as we found it.** Let f(n, σ) be the least DEF over 2-connected non-traceable
graphs with n vertices and second-smallest degree σ, and write e = n − 2σ. The constructions give these upper bounds:

| Range of e | Smallest DEF found | Construction |
|---|---|---|
| e ≤ σ + 1 | ⌊(e + 1)/2⌋ | family B(σ, t) (and the exceptional-vertex graphs at e = 3, 4) |
| σ + 2 ≤ e ≤ σ + 5 | 2 | D₂(σ, a) |
| e ≥ σ + 6 | 2 + ⌈(e − σ − 5)/2⌉ | D_π(σ, a), π ports in place of 2, DEF = π = κ |

B(σ, t): cliques S₀ = K_σ and S₁ = K_t with no edges between them, 2 single vertices joined to S₀, and σ + t single
vertices joined to S₀ ∪ S₁; n = 2σ + 2 + 2t and DEF = t + 1. `verify_families.py` rechecks some members of B and D_π.
The table matches every cell the template search solved for σ = 4 to 10 and n ≤ 6σ, but it is an envelope of
constructions, not a proved value of f. No lower bound is proved: DEF ≥ 1 everywhere is #189 itself, and DEF ≥ 2
for e ≥ 3 is Conjecture 189+. The shape is a dip: the margin grows with slope about 1/2 from n = 2σ + 4, drops back to
2 at n ≈ 3σ, then grows again.

### 3. Proved lemmas

**(f) Longest-path lemma.** Let G satisfy (H) with σ ≥ 3 and be 2-connected, and let P be a longest path. Write v₀
for the unique vertex of degree below σ if there is one.
- A vertex w off P with all its neighbours on P has distEven(w) ≥ deg(w) + 2. So under (H) it can only be v₀.
- No component of G − V(P) has exactly two vertices.
- Hence every component of G − V(P) is {v₀} or has at least three vertices.
- Status: proved for all n by the agent, with the proofs written out; tested on about 400,000 instances for the
  underlying counting bound, 0 violations. Not checked against the Lean files of vjdad4m/maths, and not reviewed by a
  human.
- What it constrains: **the structure of any non-traceable counterexample.** If #189 fails, the leftover pieces off a
  longest path must be large (at least three vertices) or the exceptional vertex. It leaves open components of size ≥ 3
  (call this Lemma Z). Another agent showed that Lemma Z plus the {v₀} case is *equivalent* to #189 in the open region,
  so this is a reformulation and not a proof. It fails as a counting argument when the leftover component is dense
  with few attachments.

**(g) Geodesic-triple lemma (Lemma G).** Let a–b–c be a geodesic (d(a,c) = 2), and let u satisfy d(a,u) = k odd,
k ≥ 3, and d(c,u) = k − 2. Then N[u] ⊆ Ev(a) ∪ Ev(b) ∪ Ev(c), where Ev(v) is the set of vertices at even distance from
v (v included).
- Proof: for w in N[u], d(a,w) is in [k−1, k+1] and d(c,w) is in [k−3, k−1]. If w is in none of the three sets, its three
  distances are odd, and consecutive ones differ by at most 1, so they are equal. The common value lies in [k−1, k+1] ∩
  [k−3, k−1] = {k−1}, which is even. Contradiction.
- **Corollary:** if the eccentricity of u is at least 3, then deg(u) ≤ 3σ − 2 (apply (H) at a, b and c).
- Status: **pending check against lefttosolve.** The proof is short and was re-checked by hand by a second agent.
  Tested with 0 violations on about 120,000 graphs. It has not been compared with lefttosolve's reduction tree. That tree (as described in our notes, unverified
  by us) already reduces #189 to diameter 3 to 5 with n ≤ (δ+1)(σ+1). We do not know whether Lemma G and the degree
  bound already appear there, so please do not take them as new.
- A related result, diam(G) ≤ 9, was also proved the same way, but it is **not new**: the reduction tree already gives
  diameter at most 5.
- What it constrains: **radius-3 and diameter-3-to-5 graphs, where every vertex has eccentricity at least 3.** There the
  maximum degree is at most 3σ − 2. It controls "vertical" vertices. Vertices whose neighbours mostly lie in their own odd
  layer are not controlled: there can be about σ of them (n = 39, σ = 13 has 13), and the best proved size bound stays
  quadratic, n ≤ σ(3σ + 1).

### 4. Data conjectures (tested, not proved)

Both come from one agent and both are conjectures with 0 failures in the data.
- **|L₃(x)| ≤ |L₁(x)| + |L₂(x)| for every vertex x**, where Lᵢ(x) is the set of vertices at distance i from x. A
  companion form |O₃(x)| ≤ |L₁(x)| + |Ev*(x)| also holds, where O₃ is the set of vertices at odd distance at least 3 and
  Ev* the set at positive even distance. At deg(x) = σ these give **n ≤ 4σ + 1.** Equality occurs at an exceptional
  vertex in the blow-up F?qb_ [3,2,1,1,3,3,3] (layers 1, 3, 3, 6, 3). Variants such as |L₃| ≤ 2|L₂| fail.
- **A two-neighbour covering lemma (C2):** for every x with deg(x) ≤ σ there are y₁, y₂ in N(x) such that no vertex is at the
  same odd distance at least 3 from x, y₁ and y₂. Together with a trivial counting step this gives n ≤ 4σ + 1.
  One neighbour is not enough (two are needed in about 158,000 cases). 0 failures on about 120,000 (H)-graphs.
- The largest n/σ found is about 3.33 asymptotically (blow-up optimisation at σ = 40, bases of at most 8 classes) and 3.375
  at σ = 20, n = 67 (the largest ratio in the 1.05-million-graph set). The earlier idea that radius-2 graphs reach 4σ
  is a small-σ effect.
- **Caveat:** the large graphs in these tests are blow-ups or close to them. The general graphs tested are small (n ≤ 9).
  The proved size bound is still quadratic, not linear.
- What it constrains: **the size of the open region, case by case on n.** A proved n ≤ 4σ + 5 would remove only the
  deep-vertex case of Lemma Z, and that estimate was not re-verified.

### 4b. Conjecture S3, the covering data, and the exhaustive check of 189+ (28 November)

**Conjecture S3 (no three scattered branches; data, not proved).** In a connected graph satisfying (H), for every
vertex x with deg(x) ≤ σ, there are no neighbours y₁, y₂, y₃ of x and vertices z₁, z₂, z₃ at distance 3 from x with
d(yᵢ, zᵢ) = 2 and d(yⱼ, zᵢ) ≥ 3 for j ≠ i. Equivalently, every minimal cover of the distance-3 layer by the
distance-2 sets of neighbours of x has at most 2 members. This would give a covering number at most 2, and a counting
argument then gives **n ≤ 4σ + 1**. The counting step is short: the covering gives |L₃| ≤ Σ aᵧ, and (H) at each
covering neighbour y gives bᵧ + aᵧ ≤ σ, so n ≤ 1 + 2σ + |T|σ with |T| ≤ 2.

**What S3 would give.** Only the linear size bound n ≤ 4σ + 1. The best proved bound is still quadratic, n ≤ σ(3σ + 1).
S3 has not been proved. Three proof attempts failed, and one of them showed that the constraints at x and at the nine
branch vertices alone cannot prove it.

**Covering data (exact, not heuristic; all covers by iterative-deepening set cover, none greedy).** On 169,605 distinct
(H)-graphs (36,264 twin-free, 133,341 with twins; sources: all graphs with n ≤ 9, blow-up families, annealed and
machine-learning-generated graphs), over every vertex of degree at most σ:
- The minimum number of neighbours needed to cover the distance-3 layer is never more than 2.
- It is 0, 1 or 2 on twin-free graphs (11,664, 24,599 and 1 graphs). The only twin-free graph that needs 2 is the 7-cycle.
- With twins it is 0, 1 or 2 on 11,630, 116,638 and 5,073 graphs.
- Counting all odd layers at least 3 instead of only the third layer gives identical numbers vertex by vertex
  (780,000 vertex rows).
- Separately, 3.48 million random weighted blow-ups of paths and cycles gave 580,683 graphs satisfying (H), none needing
  3. A further 2.7 million annealed (H)-graphs also needed at most 2.
- The inequality the covering gives is n ≤ 4σ + 1, not the data's n ≤ 4σ − 1 (for σ ≥ 2): the argument loses 2. The
  data's largest n/σ at σ ≥ 2 is 3.5.

These are data about the graphs we tested. The large ones are blow-ups or close to them, and the general graphs tested
are small (n ≤ 9).

**Exhaustive check of 189+ (data, not a proof).** Conjecture 189+ (above) says that a 2-connected non-traceable graph
with n ≥ 2σ + 3 has max distEven ≥ σ + 3. We enumerated graphs with nauty's `geng` and tested every graph with
DEF ≤ 1 for traceability by an exact subset DP:
- n ≤ 10: all 2-connected graphs (9,743,542 at n = 10). The 19 non-traceable graphs with DEF = 1 all have n = 2σ + 2,
  outside the range of 189+.
- **n = 11: complete.** All 900,969,091 graphs of minimum degree at least 2. In the range n ≥ 2σ + 3 only σ ≤ 4 matters;
  7,155 + 7,398,217 graphs with DEF ≤ 1 went through the exact DP, and none was non-traceable.
- **n = 12: partial.** The first run covered residue classes 0 to 102 of 400 of `geng -d4 -C` (12,532,979,313 graphs,
  about 26% of the estimated total); the continuation had finished classes 103 to 157 when this was written (so 158 of
  400, about 40%), with no non-traceable graph with DEF ≤ 1 in any of them. The rest of minimum degree 4 is still running.
  Minimum degree 2 and 3 at n = 12 (about 1.6 × 10¹¹ graphs) was not run.
- No counterexample to 189+ was found anywhere. So the statement "every 2-connected graph on at most 11 vertices
  satisfies 189+" is checked; n = 12 is not finished.
- Cross-check: the D₂ and B families were rebuilt and tested by an independent exact DP and networkx for σ = 3 to 6
  (42 graphs, n ≤ 22). All are non-traceable, with the claimed κ and DEF.

Files: this data comes from the main working repository (`sprint/fable2-intuition/I4` for the covering data,
`sprint/fable2-conjectures/J2` for the enumeration); the scripts are not in this folder.

### 5. Routes we now regard as dead

"Dead" means: we could not find a version of the route that survives the data, and for each we give why. It does not mean
a proof is impossible.
- **Toughness (via Sanka–Shan on G ∨ K₁).** Both usable forms of the key lemma are refuted by the families in section 1.
  Before that, 105 graphs with an exceptional low-degree vertex escaped both the join route and the G − u route, though
  all 105 are traceable. The theorems of Hoàng–Robin (needs toughness at least 2.5) and Shan–Tanyel (needs 4-tough)
  do not apply, since τ(G ∨ K₁) is below 2 in every tested graph. The remaining gap is a lemma "small cut forces small n"
  that uses σ₂ and handles the exceptional vertex.
- **Forbidden induced subgraphs and structural classes.** No small induced subgraph is absent from the open-region
  graphs. Claws occur in about 91% of 45,313 region graphs, so claw-free theorems (Matthews–Sumner, Duffus–Gould–Jacobson)
  cover at most about 10%. Chordal, AT-free, interval and distance-hereditary graphs are each minorities. "Open region
  implies blow-up of a base with few classes" is false in the data. The theorem statements here were written from memory.
  The pattern checks used a subset of 8,881 graphs from structured or annealed sources.
- **Spectral and expansion theorems.** Every spectral Hamiltonicity result we know fails on the families E_m and F_L, by
  a factor of about 2 to 4, because they need density near 1 (our graphs have about half the needed edges) or
  pseudorandom expansion (E_m has large independent sets). (H) has no known eigenvalue form. **Status unclear for
  precision:** this is a literature sweep from search snippets and abstracts and from memory, not from full papers.
- Also killed by the longest-path and extremal sweeps: decomposing around one vertex, clique-chain structure,
  hereditary and local classes, and cutting at a BFS layer (no selector for the vertex, no proof). The independent twin
  classes in the data defeat closure, single-vertex decompositions and clique covers alike.

### 6. Where this leaves vjdad4m/maths and others

A quick map of which result bears on which case:

| Case in the open region | Relevant result | Direction |
|---|---|---|
| κ = 2, n near 3σ | P5[2,T,2,T,T−1] | Refutes any "small cut, small n" lemma using σ in place of σ₂ |
| κ = 2 or 3, a cut leaving many components | IICCII, CCICCI | Refute the true-σ₂ toughness lemma |
| κ = 2, n from 3σ + 2 to 3σ + 5 | D₂(σ, a) | Non-traceable with DEF = 2: (H) is sharp to within one unit |
| Min cut with three components (κ = σ − 2) | F_L, from the main README | Refutes "two sides" lemmas |
| Non-traceable counterexample structure (any κ) | Longest-path lemma (f) | Leftover components off a longest path are {v₀} or have ≥ 3 vertices |
| Radius 3, diameter 3 to 5 | Lemma G, deg ≤ 3σ − 2 | Caps the degree of every vertex; pending check against lefttosolve |
| Size of the region | n ≤ 4σ + 1 (conjecture), proved n ≤ σ(3σ + 1) | Data-supported linear bound, not proved |

All of this is computer-assisted exploration plus short hand proofs by AI agents. No human mathematician has reviewed it.
The proofs for (f) and (g) have not been put into Lean.
