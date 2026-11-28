# Six open unit-fraction questions, answered with machine-checked certificates

Six results found on 25 November 2026. Each comes with a certificate you can check yourself and a Lean 4 proof checked by Lean's kernel, using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` and no `native_decide`.

| # | Result | Size |
|---|---|---|
| 1 | A solution of the **coprime, 1-excluded variant of Erdős Problem #307** | 973 integers (implicit) |
| 2 | An **odd solution of Znám's problem** | 24 integers (explicit) |
| 3 | An **odd Giuga sequence** | 26 integers (explicit) |
| 4 | A solution of **Brenton–Hill's equation with n₀ = 2** | 888 integers (implicit) |
| 5 | A **Giuga sequence of value 2** | 889 integers (implicit) |
| 6 | **Two distinct Giuga sequences with the same product** | 887 and 889 integers (implicit) |

None of these touches the prime versions (Erdős #307 for primes, odd primary pseudoperfect numbers, odd Giuga numbers, Giuga's conjecture). All of those remain open.

Please treat these as **new claims awaiting independent review**. Corrections, and prior art we missed, are very welcome: open an issue.

## The questions, and where they were posed

1. **Erdős #307, coprime variant.** Find finite sets P, Q of integers > 1, each pairwise coprime, with 1 ∉ P ∪ Q and (Σ 1/p)(Σ 1/q) = 1. It is listed as research open, with "no examples known", in google-deepmind/formal-conjectures (`erdos_307.variants.coprime_one_notMem`) and on erdosproblems.com/307.
2. **Odd Znám.** Find odd integers > 1, each a proper divisor of (product of the others) + 1. Brenton–Joo (1995) wrote that "no solution … is known with each nᵢ odd". Brenton–Hill (1988) showed that one needs at least 12 terms. Wikipedia, 2005–2026, says "It is unknown whether there are any solutions to Znám's problem using only odd numbers".
3. **Odd Giuga sequence.** Find odd integers with Σ 1/x − 1/∏x a positive integer. This is Borwein–Borwein–Borwein–Girgensohn, *Amer. Math. Monthly* 103 (1996), Problem 3. Brenton–Joo (1995) also note that none was known.
4. **Brenton–Hill, n₀ = 2.** Find pairwise-coprime integers ≥ 2 with Σ 1/x + 1/∏x = 2. Brenton–Hill (1988) write that "no solution to (2) is known for n₀ > 1"; Brenton–Vasiliu (2002) call it "an unsolved problem".
5. **Giuga value 2.** BBBG (1996), Problem 7: "Are there Giuga sequences with a sum minus product value higher than 1?"
6. **Same product.** BBBG (1996), Problem 8: "Are there two distinct Giuga sequences whose elements have the same product?"

## Check it yourself

| Result | Command | Needs |
|---|---|---|
| Odd Znám | `python3 odd-znam/check.py` | plain Python |
| Odd Giuga | `python3 odd-giuga/check.py` | plain Python |
| Erdős #307 | `python3 erdos307-coprime/verify_chain.py erdos307-coprime/certificate.txt` | `pip install gmpy2` |
| Erdős #307 (second verifier) | `python3 erdos307-coprime/verify_independent.py erdos307-coprime/certificate.txt` | plain Python |
| Results 4–6 | `python3 value-two/verify_chain.py value-two/certificate.txt` | `gmpy2` |

The explicit results (2, 3) are checked straight from the definition; the largest numbers have 62,037 and 351,997 digits. The implicit results (1, 4–6) have elements far too large to write down. Each is given by a list of small numbers (the *deviations*), and every property is certified from residues. See `erdos307-coprime/README.md` and `value-two/README.md`.

**Lean, all six:**

```
cd lean
lake exe cache get
lake build
```

| Result | Lean theorem |
|---|---|
| 1 | `Erdos307.coprime_one_notMem_solved` |
| 2 | `ZnamOdd.odd_znam_solution` |
| 3 | `GiugaOdd.odd_giuga_sequence` |
| 4 | `Erdos307.ValueTwoSolution.brentonHill_value_two` |
| 5 | `Erdos307.ValueTwoSolution.giuga_value_two` |
| 6 | `Erdos307.ValueTwoSolution.giuga_same_product` |

The additions of 27–28 November (below) build in the same project; their theorem names are listed in each section.
`lake env lean Axioms.lean` prints the axioms of every main theorem.

Results 1 and 2 are registered in the [Palomar](https://palomar-registry.org/) registry as [PALOMAR-2026-11-26-000045](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000045), independently re-verified with three separate proof kernels. Results 3–6 are registered as [PALOMAR-2026-11-27-000035](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000035).

## How it was found

All six come from one method, a **residue-steered implicit descent** (details in `docs/METHOD.md`):

- **Steering.** Grow a set of pairwise-coprime integers one element at a time. Each step replaces the current *deviation* D (how far the reciprocal sum is from the target, scaled) with a freely chosen D′ ≡ −E (mod D). A wide beam search steers D to the target: +1 for Znám-type, −1 for Giuga-type.
- **Implicit state.** The elements grow doubly exponentially, so they are never written down. A state is just its list of deviations, and integrality, coprimality and oddness are certified from residues.
- **Formal check.** A Lean checker, proved sound by induction along the chain, is run on each certificate by the kernel.
- **The value-2 trick.** Since 1/2 + 1/3 + 1/5 = 1 + 1/30, swapping 30 for {2, 3, 5} raises the value by exactly 1 and keeps the product. So one 830-step chain gives results 4, 5 and 6.

The single step goes back to Brenton & Hill (1988), Brenton & Bruner (1994) and Brenton & Joo (1995). What we believe is new is the long, search-steered descent through arbitrary deviations, its implicit representation and residue certification, and the formal check. See `docs/PRIOR_ART.md`.

## Repository layout

```
erdos307-coprime/   result 1: certificate (914 deviations), two verifiers
odd-znam/           result 2: the 24 numbers, check.py, check.gp
odd-giuga/          result 3: the 26 numbers, check.py
value-two/          results 4-6: certificate (831 deviations), verifier
lean/               Lean 4 + Mathlib: all theorems and the support library (Axioms.lean prints their axioms)
search/             the search programs (beam descents in C, closing search in Python)
docs/               METHOD.md, PRIOR_ART.md
coprime-six/        addition A: Znám and Giuga with every term coprime to 6 (certificate, verifiers, generator)
giuga-family/       addition B: eight Giuga sequences with one product (seeds, certificates, verifiers, generator)
brenton-hill-plus/  addition C: "+ form" chains for 194 values of n, verifier, collation script
wowii-189-notes/    Written on the Wall II #189: refuting families and notes
```

## Credits and AI use

**How this was produced.** The mathematics here (methods, searches, proofs, verifiers and drafting) was produced by AI agents (Claude, Anthropic). Doug Phillips ran the project: he set the goals, directed the work, and is responsible for publishing it and for corrections. He did not independently verify the mathematics. In [CRediT](https://credit.niso.org/) terms his roles are Project administration, Resources, and Conceptualization in the sense of setting the research goals. Following the Leiden Declaration, AI systems are not listed as authors.

**Verification and review.** Correctness of the stated theorems rests on Lean kernel checks, independently re-verified by the Palomar registry with three separate kernels, and on independent verifier programs. **No human mathematician has yet reviewed this work.** Expert review and corrections are very welcome.

In more detail:

- **Claude (Anthropic):** the reductions and the Lean library, the residue checkers and their soundness proofs, the verifiers, and the Giuga and value-2 adaptations.
- **A second Claude session:** the residue-only beam searches that found the certificates (`search/`), and an independent verifier.
- **Gemini (Google):** earlier rounds of the surrounding project (lower bounds and obstruction results), not included here.

Correctness does not rest on trusting any model: the explicit results are checked by short scripts anyone can read, and all six are checked by Lean's kernel.

## Added 27 and 28 November 2026: further results, and what each one is

Six additions to the six results above. They differ in strength, so each one is labelled. None of them touches the
prime versions of these problems, and none has been reviewed by a human mathematician.

| | Result | Status |
|---|---|---|
| A | Znám solution with 368 terms and Giuga sequence with 370 terms, every term coprime to 6 | Lean-checked; "new as far as checked" |
| B | Eight distinct pairwise-coprime Giuga sequences of value 1 with the same product and the same length (200) | Lean-checked; strengthens Borwein et al. Problem 8 |
| C | Brenton–Hill "+ form" data: which n lie in a pairwise-coprime solution of Σ 1/x + 1/∏x = 1 | Data (chain certificates, independent verifier), not Lean |
| D | Infinite-family lemmas for Znám and Giuga sequences | Lean-checked formalisation of classical results |
| E | Length mod 8 for all-odd Giuga sequences and all-odd Znám solutions | Lean-checked; generalises a prime-case result of Hughes and of Mavrotheris (see below) |
| F | Turán graph maximises the augmented Sombor index (Xu–Das–Bera Conjecture 4.1) | Lean-checked; Palomar PALOMAR-2026-11-28-000044; separate repository |

All Lean statements below build in `lean/` together with results 1–6. `lake env lean Axioms.lean` prints the axioms of
every main theorem: each depends only on `propext`, `Classical.choice` and `Quot.sound`. A search finds no `sorry` and
no `native_decide`.

### A. Znám and Giuga with every term coprime to 6

**Statement.** There are 368 distinct integers greater than 1, none divisible by 2 or 3, each a proper divisor of
(the product of the others) + 1; equivalently Σ 1/x + 1/∏x = 1. Adding two more numbers gives a Giuga sequence of
value 1 with 370 terms, none divisible by 2 or 3 (that is, Σ 1/x − 1/∏x = 1).

**What it is and is not.** Result 2 above has all terms odd. Here the terms avoid both 2 and 3. Brenton–Hill (1988),
p. 61, Question 2 asks whether, for classes C of integers other than "all integers ≥ 2" (they mention the primes and the
odd integers), the equation can be solved for any prefix inside C. One solution with all terms coprime to 6 is an
existence instance inside a class. **It is not an answer to Question 2.** We did not find an earlier example or
statement for "no term divisible by 2 or 3", for either Znám or Giuga, in the sources we read (Brenton–Hill 1988,
Brenton–Bruner 1994, Brenton–Joo 1995, BBBG 1996, Wikipedia, MathWorld, OEIS, recent arXiv listings). So the claim is
**new as far as checked**. We did not reach Brenton–Vasiliu (2002), Butske–Jaje–Mayernik (2000), non-English sources or
any forward-citation search, so a prior example may exist. The full list is at the end of this section.

This is the proper Znám problem: the last term is not equal to (product of the others) + 1.

**The two-term step is not new.** Going from a Znám solution with product M to a Giuga sequence uses two new terms a and
b with (a − M)(b − M) = M² − 1. This is the Giuga-sign analogue of Brenton–Hill (1988) Proposition 12 and of
Brenton–Bruner (1994) Lemma 2, which append M + F and M + G when M² + 1 = FG. The algebra is the same with the sign
flipped. We did not find the Giuga-sign form stated, but we do not call it a new lemma.

**How it was found.** The same residue-steered descent as results 1 to 6, started from the 26 primes 5, 7, 11, …, 107
and run for 342 beam steps. The terms are implicit, given by a list of 343 deviations (the last two are 878742 and 1).

**Check it** (in `coprime-six/`).
- `python3 verify6.py znam6_chain.txt` (about 0.1 s). It checks that the seed is coprime to 6 and pairwise coprime,
  recomputes the first deviation, checks integrality, coprimality, properness and residues mod 2 and 3 at every step,
  builds the two Giuga terms, and fails on a perturbed chain. `python3 crosscheck_prefix.py znam6_chain.txt 10` builds
  the first ten added terms explicitly and checks them from the definition.
- Lean: `Erdos307.CoprimeSix.znam_solution_coprime_six` and `Erdos307.CoprimeSix.giuga_sequence_coprime_six`
  (`lean/Erdos307/CoprimeSix/`), proved by checking the 343 deviations with `decide +kernel`. `gen6.py` regenerates
  the certificate file `Cert.lean` from the chain.

**Not done.** Terms coprime to 30. No obstruction is known; the search stalled and the result is inconclusive.

### B. Eight Giuga sequences with the same product

**Statement.** There are eight distinct sets T₁, …, T₈, each pairwise coprime, each a Giuga sequence of value 1
(Σ 1/x − 1/∏x = 1), all with the same product and all with exactly 200 terms.

**Relation to the problem.** Borwein–Borwein–Borwein–Girgensohn (1996), Problem 8, asks only for two distinct Giuga
sequences with the same product. Result 6 above answers that. This is a strengthening: more sequences, the same value,
the same length, and pairwise coprime terms. It is not a new stated problem.

**How.** Three mutually coprime blocks of three terms can each be swapped for another block with the same product and the
same reciprocal sum:
- {2, 55, 57} and {3, 5, 418}
- {37, 191, 161417} and {41, 127, 219077}
- {59, 521, 617927} and {89, 131, 1629167}

Swapping any subset of the three blocks leaves the product, the value and the length unchanged, which gives 2³ = 8
sequences. One 183-step chain certifies all eight, because they share the same starting data. Four sequences of length
211 were also verified using two blocks ({2, 55, 57} / {3, 5, 418} and {53, 181, 282367} / {71, 97, 393313}). We did
**not** reach 16, and we do not claim "for every k": no block was found with more than one alternative.

**Check it** (in `giuga-family/`).
- `python3 verify_family.py verify_pair.py chain_r3.txt 2,55,57/3,5,418 37,191,161417/41,127,219077 59,521,617927/89,131,1629167`
  checks all eight seeds against the one chain, checks that they share the starting data and are distinct, and writes
  one chain file per seed (`chain_r3_000.txt` … `chain_r3_111.txt`).
- Lean: `Erdos307.GiugaFamily.Fam8.giuga_family` states injectivity, the Giuga condition with value 1, pairwise
  coprimality, equal products and length 200 for all eight. `gen.py` regenerates `Fam8.lean` from the chain.

### C. Brenton–Hill "+ form" data

**Statement (finite data).** For every n with 2 ≤ n ≤ 125, and for 194 of the 199 values 2 ≤ n ≤ 200, there is a set of
pairwise-coprime integers ≥ 2 that contains n and satisfies Σ 1/x + 1/∏x = 1.

**Relation to the open question.** This is the case n₀ = 1, k = 1, n₁ = n of Brenton–Hill's Conjecture 1, for finitely
many n. The conjecture itself (Erdős offered $100 for it) is untouched.

**Not reached:** n = 126, 150, 156, 180, 198. These are time-limited search failures, **not** negative results. The
n = 126 search was still running when this was written.

**Status.** Data, not Lean. 97 of the values come from earlier Giuga chains that happen to pass through deviation +1
(`chains_from_giuga/`), and 97 from new beam runs (`chains/`). Solutions have from 2 up to 1,631 terms.

**Check it** (in `brenton-hill-plus/`). `python3 vplus.py chains/plus_<n>.txt` checks one chain: the seed is pairwise
coprime, the first deviation is recomputed, every step is checked, and the chain stops at deviation 1. Short examples
are rebuilt explicitly, for example n = 11 lies in {11, 2, 3, 23, 31}. `python3 collate.py` re-verifies all 194 chains
and prints the coverage and the missing values.

### D. Infinite-family lemmas

These are Lean formalisations of classical constructions. **They are not new mathematics.** The two-term extension is
Brenton–Hill Proposition 12 and Brenton–Bruner Lemma 2, and the one-term extension M + 1 is older still.

Let S be a pairwise-coprime solution of Σ 1/x + 1/∏x = 1 with product M. In Lean (`lean/Erdos307/GiugaFamily/Continuation.lean`,
namespace `Erdos307.GiugaFamily`):
- `znam_ext_one`: S ∪ {M + 1} is again a solution (the new term is an improper divisor, `znam_ext_one_improper`).
- `znam_ext_two` and `znam_ext_two_eq`: S ∪ {M + d, M + e} is a solution when d·e = M² + 1, and conversely.
- `znam_infinite`: every solution lies in an injective family of infinitely many solutions.
- `giuga_of_znam`, `giuga_of_znam_pair`, `giuga_infinite`: the Giuga-sign versions (append M − 1, or M + d and M + e with
  d·e = M² − 1; infinitely many pairwise-coprime Giuga sequences of value 1 containing S).
- `no_odd_ext_one`, `no_odd_ext_two`: if M is odd, every one- or two-term extension of this kind contains an even term,
  so these continuations cannot keep a solution all-odd or coprime to 6. We did not find this stated, and did not check
  it against Brenton–Hill or Butske–Jaje–Mayernik. It is a short parity argument, so treat "new" with caution.

### E. Length mod 8 for all-odd Giuga sequences and Znám solutions

**Prior art, read this first.** The same mod 8 count for **prime** factor sets is already proved, in two independent
places:
- T. B. Hughes, *How Many Prime Factors Could a Counterexample to Giuga's Conjecture Have?*, Palomar entry
  [PALOMAR-2026-11-26-000006](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000006), Proposition 14:
  a Giuga counterexample with prime-factor set P and value v has |P| ≡ v + 1 (mod 8), proved by quadratic reciprocity.
- N. Mavrotheris, *Characteristic-Vector Congruences for Weak Primary Pseudoperfect and Giuga numbers*, Zenodo,
  August 2026, [doi:10.5281/zenodo.22085830](https://doi.org/10.5281/zenodo.22085830): the prime case for both Giuga
  numbers and weak primary pseudoperfect numbers, by a lattice method; odd Giuga numbers need at least 18 prime factors
  and odd primary pseudoperfect numbers at least 16.

The mod 4 versions are older: BBBG (1996) show m − v ≡ 1 (mod 4) for all-odd Giuga sequences, and Brenton–Hill (1988),
Proposition 15, case 3, show that an all-odd Znám solution has length ≡ 0 (mod 4).

**Statement.** An all-odd Giuga sequence of value v has length ≡ v + 1 (mod 8); an all-odd Znám solution has
length ≡ 0 (mod 8); this rules out odd Giuga lengths 14 and 22 (BBBG 1996 left m = 14 open, "another approach is
needed") and odd Znám lengths 12 and 20.

**What is ours.** Hughes and Mavrotheris work with the distinct prime factors of one squarefree number. Our proof uses
Jacobi symbols in place of Legendre symbols, so it applies to arbitrary pairwise-coprime odd terms, which may be
composite. That is the setting of Giuga *sequences*, and it is what settles BBBG's m = 14 question for them. The
argument is the same reciprocity count as Hughes's, generalised. Pairwise coprimality is not assumed: it follows from
the equation. "Znám solution" here means any odd solution of Σ 1/x + 1/∏x = 1, proper or not. Combined with the
known small cases, the shortest possible all-odd Giuga sequence of value 1 has at least 18 terms and the shortest
all-odd Znám solution at least 16; our examples have 26 and 24 (both fit the congruences, as do the 370 and 368 terms
of addition A).

**Credit and what we checked.** Hughes and Mavrotheris proved this congruence for the **prime** factors of one
number. We read both primary sources (Hughes's `giuga_card_mod_eight` in his `Challenge.lean` is stated for
`n.primeFactors.card`, and Mavrotheris states it for the prime divisors). **Neither states it for non-prime terms.**
Our extension to pairwise-coprime odd terms is a short Jacobi-for-Legendre change in the same argument.

**Check it.** Lean, `lean/Erdos307/OddLength.lean`, namespace `Erdos307.OddLength`:
- `odd_giuga_value_card_mod_eight`: all terms odd and Σ N/x = vN + 1 with N = ∏ x imply |S| ≡ v + 1 (mod 8).
- `isGiuga_one_odd_card_mod_eight`: the same for the library's `IsGiuga S 1`, giving |S| ≡ 2 (mod 8).
- `odd_znam_card_mod_eight`, `odd_znam_rat_card_mod_eight`: all terms odd and Σ 1/x + 1/∏x = 1 imply |S| ≡ 0 (mod 8).
- `odd_giuga_card_ne_14_22`, `odd_znam_card_ne_12_20`: the corollaries.

### F. The Turán graph and the augmented Sombor index (separate repository)

**Statement.** For a k-partite graph G of order n ≥ 3 with no K₂ component, the augmented Sombor index ASO(G) is at
most ASO of the Turán graph T(n, k), with equality only for the Turán graph (Xu–Das–Bera, Conjecture 4.1; the connected
case is also stated). Lean-checked, standard axioms only, no `sorry`, no `native_decide`. The proof uses a Lean-checked
interval branch-and-bound (1,503 boxes, about 90 seconds in the kernel).

- Repository: [aso-turan-lean](https://github.com/duggiephresh/aso-turan-lean), pinned at commit
  `3d9b73d7f516da83a4017b3619ea27e18b4c0398`.
- Palomar: [PALOMAR-2026-11-28-000044](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000044).
- [View in Lean](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Fduggiephresh%2Faso-turan-lean%2F3d9b73d7f516da83a4017b3619ea27e18b4c0398%2FChallenge.lean)
  (the statement, as stated in `Challenge.lean`; the proof is in `Solution.lean` in the same repository).

Status: proved by AI agents and checked by the Lean kernel; not human-reviewed. This is not an Egyptian-fraction
result. It is listed here because it comes from the same setup.

### G. Odd-length congruence, as a standalone package (item E)

The length-mod-8 theorem of item E, packaged for the Palomar registry with a self-contained proof (Jacobi symbols,
reciprocity, mod 8).

- Repository: [palomar-odd-length](https://github.com/duggiephresh/palomar-odd-length), pinned at commit
  `a7a4bec0924c120a54da1fe7c419ebaa39e09caf`.
- [View in Lean](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Fduggiephresh%2Fpalomar-odd-length%2Fa7a4bec0924c120a54da1fe7c419ebaa39e09caf%2FChallenge.lean)
  (the statement; the proof is in `Solution.lean`).
- Palomar: (Palomar: pending).
- Credit: for the **prime** case this is the theorem of T. B. Hughes (Palomar PALOMAR-2026-11-26-000006, Proposition 14)
  and N. Mavrotheris (Zenodo, doi:10.5281/zenodo.22085830). Neither states it for non-prime terms, which we checked in
  their primary sources. Only the extension to pairwise-coprime odd terms, which may be composite, is ours.

### Sources not reached in the novelty checks

Brenton–Vasiliu, *Math. Mag.* 75 (2002) (only secondary mentions); Butske–Jaje–Mayernik, *Math. Comp.* 69 (2000) (the
site returned HTML, not the paper); Brenton–Joo (1995) beyond Lemma 1; Chinese-language Znám papers (Cao, Sun); Hobart's
survey; any MathSciNet or Google Scholar forward-citation search; an open formal-conjectures pull request (#8203) that
matched "znam" and was not opened. One MathOverflow and Math.SE search found no threads, and is not exhaustive.

## License and citation

Code (`*.py`, `*.c`, `*.gp`, `*.lean`) is under the Apache License 2.0 (`LICENSE`). Data and documentation (`*.txt`, `*.md`) are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). To cite, see `CITATION.cff`.
