import Erdos307.ValueTwo

/-!
# Continuation facts for `∑ 1/x + 1/∏ x = 1` and Giuga sequences (V7, 2026-11-28)

`IsZnamEq S`: integers `> 1`, pairwise coprime, `∑ 1/x + 1/∏ x = 1` (the "+" / improper-Znám equation; the vocabulary
of `value_two_package`).

* `znam_ext_one`: `S ∪ {M + 1}` (M = ∏ S) is again a solution. The new term is an *improper* divisor:
  `(∏ of the others) + 1 = M + 1` (`znam_ext_one_improper`).
* `znam_ext_two`: for `d * e = M² + 1`, `S ∪ {M + d, M + e}` is again a solution (two new terms, coprime).
* `znam_ext_two_eq`: conversely every two-term extension has this form, `(a − M)(b − M) = M² + 1`.
* `no_odd_ext_two`, `no_odd_ext_one`: if `M` is odd, every one- or two-term extension contains an even term.
* `znam_infinite`: every solution lies in solutions of every larger size (an injective family `ℕ → Finset ℕ`).
* `giuga_of_znam`: `S ∪ {M − 1}` is a Giuga sequence of value 1 (M ≥ 3); `giuga_of_znam_pair`: for `d * e = M² − 1`,
  `S ∪ {M + d, M + e}` is a Giuga sequence of value 1. `giuga_infinite`: every solution `S` lies in Giuga sequences
  of value 1 of every larger size.
-/

namespace Erdos307.GiugaFamily

open Erdos307 Finset

/-- Integers `> 1`, pairwise coprime, with `∑ 1/x + 1/∏ x = 1`. -/
def IsZnamEq (S : Finset ℕ) : Prop :=
  (∀ x ∈ S, 1 < x) ∧ (S : Set ℕ).Pairwise Nat.Coprime ∧
    (∑ x ∈ S, (x : ℚ)⁻¹) + (∏ x ∈ S, (x : ℚ))⁻¹ = 1

lemma prod_pos_of {S : Finset ℕ} (h : ∀ x ∈ S, 1 < x) : 0 < ∏ x ∈ S, x :=
  Finset.prod_pos fun x hx => by have := h x hx; omega

lemma le_prod_of_mem {S : Finset ℕ} (h : ∀ x ∈ S, 1 < x) {x : ℕ} (hx : x ∈ S) : x ≤ ∏ y ∈ S, y :=
  Nat.le_of_dvd (prod_pos_of h) (Finset.dvd_prod_of_mem _ hx)

/-- Insert a coprime element: pairwise coprimality is kept. -/
lemma pairwise_insert_coprime {S : Finset ℕ} {a : ℕ} (hS : (S : Set ℕ).Pairwise Nat.Coprime)
    (ha : ∀ x ∈ S, Nat.Coprime a x) : ((insert a S : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime := by
  rw [Finset.coe_insert]
  exact hS.insert fun x hx _ => ⟨ha x hx, (ha x hx).symm⟩

/-- `a` coprime to `∏ S` is coprime to every element of `S`. -/
lemma coprime_of_coprime_prod {S : Finset ℕ} {a : ℕ} (h : Nat.Coprime a (∏ y ∈ S, y)) :
    ∀ x ∈ S, Nat.Coprime a x := fun x hx => h.coprime_dvd_right (Finset.dvd_prod_of_mem _ hx)

lemma sum_eq_of_znam {S : Finset ℕ} (h : IsZnamEq S) :
    (∑ x ∈ S, (x : ℚ)⁻¹) = 1 - (∏ x ∈ S, (x : ℚ))⁻¹ := by
  have := h.2.2; linarith

lemma prodQ (S : Finset ℕ) : (∏ x ∈ S, (x : ℚ)) = ((∏ x ∈ S, x : ℕ) : ℚ) := by push_cast; rfl

/-- **One-term continuation.** -/
theorem znam_ext_one {S : Finset ℕ} (h : IsZnamEq S) :
    (∏ x ∈ S, x) + 1 ∉ S ∧ IsZnamEq (insert ((∏ x ∈ S, x) + 1) S) := by
  set N := ∏ x ∈ S, x with hN
  have hNpos : 0 < N := prod_pos_of h.1
  have hnot : N + 1 ∉ S := fun hm => by have := le_prod_of_mem h.1 hm; omega
  refine ⟨hnot, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · omega
    · exact h.1 x hx
  · refine pairwise_insert_coprime h.2.1 (coprime_of_coprime_prod ?_)
    show Nat.Coprime (N + 1) N
    simp
  · rw [Finset.sum_insert hnot, Finset.prod_insert hnot, sum_eq_of_znam h, prodQ S, ← hN]
    have hq : (N : ℚ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have hq1 : (N : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- The new term of the one-term continuation is an improper divisor: the product of the others plus one is
`M + 1` itself. -/
theorem znam_ext_one_improper {S : Finset ℕ} (h : IsZnamEq S) :
    ∏ y ∈ (insert ((∏ x ∈ S, x) + 1) S).erase ((∏ x ∈ S, x) + 1), y + 1 = (∏ x ∈ S, x) + 1 := by
  rw [Finset.erase_insert (znam_ext_one h).1]

/-- **Two-term continuation**: `(a − M)(b − M) = M² + 1`. -/
theorem znam_ext_two {S : Finset ℕ} (h : IsZnamEq S) {d e : ℕ}
    (hde : d * e = (∏ x ∈ S, x) ^ 2 + 1) :
    (∏ x ∈ S, x) + d ∉ S ∧ (∏ x ∈ S, x) + e ∉ S ∧ (∏ x ∈ S, x) + d ≠ (∏ x ∈ S, x) + e ∧
      IsZnamEq (insert ((∏ x ∈ S, x) + d) (insert ((∏ x ∈ S, x) + e) S)) := by
  set N := ∏ x ∈ S, x with hN
  have hNpos : 0 < N := prod_pos_of h.1
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hde)
  have he : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hde)
  have hdS : N + d ∉ S := fun hm => by have := le_prod_of_mem h.1 hm; omega
  have heS : N + e ∉ S := fun hm => by have := le_prod_of_mem h.1 hm; omega
  have hne : N + d ≠ N + e := by
    intro h'
    have hde' : d = e := by omega
    subst hde'
    rcases le_or_gt d N with h1 | h1
    · have : d * d ≤ N * N := Nat.mul_le_mul h1 h1
      nlinarith
    · have : (N + 1) * (N + 1) ≤ d * d := Nat.mul_le_mul h1 h1
      nlinarith
  -- coprimality via Bézout identities in ℤ
  have hcopN : ∀ {u v : ℕ}, u * v = N ^ 2 + 1 → Nat.Coprime (N + u) N := by
    intro u v huv
    rw [← Nat.isCoprime_iff_coprime]
    refine ⟨(v : ℤ), -((v : ℤ) + N), ?_⟩
    have : ((u : ℤ) * v) = (N : ℤ) ^ 2 + 1 := by exact_mod_cast huv
    push_cast; linear_combination this
  have hab : Nat.Coprime (N + d) (N + e) := by
    rw [← Nat.isCoprime_iff_coprime]
    refine ⟨(e : ℤ), -(N : ℤ), ?_⟩
    have : ((d : ℤ) * e) = (N : ℤ) ^ 2 + 1 := by exact_mod_cast hde
    push_cast; linear_combination this
  have hdN := hcopN hde
  have heN := hcopN (show e * d = N ^ 2 + 1 by rw [mul_comm]; exact hde)
  have heS' : N + d ∉ insert (N + e) S := by
    rw [Finset.mem_insert, not_or]; exact ⟨hne, hdS⟩
  refine ⟨hdS, heS, hne, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · omega
    rcases Finset.mem_insert.mp hx with rfl | hx
    · omega
    · exact h.1 x hx
  · refine pairwise_insert_coprime (pairwise_insert_coprime h.2.1 (coprime_of_coprime_prod heN)) ?_
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hab
    · exact coprime_of_coprime_prod hdN x hx
  · rw [Finset.sum_insert heS', Finset.prod_insert heS', Finset.sum_insert heS, Finset.prod_insert heS,
      sum_eq_of_znam h, prodQ S, ← hN]
    have hq : (N : ℚ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have hqd : (N : ℚ) + d ≠ 0 := by positivity
    have hqe : (N : ℚ) + e ≠ 0 := by positivity
    have hdeq : (d : ℚ) * e = (N : ℚ) ^ 2 + 1 := by exact_mod_cast hde
    push_cast
    field_simp
    linear_combination (-1 : ℚ) * hdeq

/-- The defining identity of any extension by two new terms: `a * b = M * (a + b) + 1`. -/
theorem znam_ext_two_eq {S : Finset ℕ} (h : IsZnamEq S) {a b : ℕ} (haS : a ∉ insert b S) (hbS : b ∉ S)
    (h' : IsZnamEq (insert a (insert b S))) :
    a * b = (∏ x ∈ S, x) * (a + b) + 1 := by
  set N := ∏ x ∈ S, x with hN
  have hNpos : 0 < N := prod_pos_of h.1
  have ha : 1 < a := h'.1 a (Finset.mem_insert_self _ _)
  have hb : 1 < b := h'.1 b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have e2 := h'.2.2
  rw [Finset.sum_insert haS, Finset.prod_insert haS, Finset.sum_insert hbS, Finset.prod_insert hbS,
    sum_eq_of_znam h, prodQ S, ← hN] at e2
  have hq : (N : ℚ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hqa : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqb : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at e2
  field_simp at e2
  have : (a : ℚ) * b = N * (a + b) + 1 := by linear_combination -e2
  exact_mod_cast this

/-- **No odd two-term extension.** If the product is odd, one of the two new terms is even. -/
theorem no_odd_ext_two {S : Finset ℕ} (h : IsZnamEq S) (hodd : Odd (∏ x ∈ S, x)) {a b : ℕ}
    (haS : a ∉ insert b S) (hbS : b ∉ S) (h' : IsZnamEq (insert a (insert b S))) :
    ¬ (Odd a ∧ Odd b) := by
  have key := znam_ext_two_eq h haS hbS h'
  rintro ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩
  obtain ⟨k, hk⟩ := hodd
  rw [hk] at key
  -- (2p+1)(2q+1) = (2k+1)(2p+2q+2) + 1, i.e. 4(p-k)(q-k) = 4(k²+k) + 2: impossible mod 4
  have hz : (4 : ℤ) * (((p : ℤ) - k) * ((q : ℤ) - k)) = 4 * ((k : ℤ) * k + k) + 2 := by
    have : ((2 * p + 1 : ℕ) : ℤ) * ((2 * q + 1 : ℕ) : ℤ) =
        ((2 * k + 1 : ℕ) : ℤ) * (((2 * p + 1 : ℕ) : ℤ) + ((2 * q + 1 : ℕ) : ℤ)) + 1 := by
      exact_mod_cast key
    push_cast at this; linear_combination this
  omega

/-- **No odd one-term extension.** The only one-term extension is by `M + 1`, which is even when `M` is odd. -/
theorem no_odd_ext_one {S : Finset ℕ} (h : IsZnamEq S) (hodd : Odd (∏ x ∈ S, x)) {a : ℕ} (haS : a ∉ S)
    (h' : IsZnamEq (insert a S)) : a = (∏ x ∈ S, x) + 1 ∧ ¬ Odd a := by
  set N := ∏ x ∈ S, x with hN
  have hNpos : 0 < N := prod_pos_of h.1
  have ha : 1 < a := h'.1 a (Finset.mem_insert_self _ _)
  have e2 := h'.2.2
  rw [Finset.sum_insert haS, Finset.prod_insert haS, sum_eq_of_znam h, prodQ S, ← hN] at e2
  have hq : (N : ℚ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hqa : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at e2
  field_simp at e2
  have h2 : (a : ℚ) = N + 1 := by linear_combination -e2
  have h3 : a = N + 1 := by exact_mod_cast h2
  refine ⟨h3, ?_⟩
  rw [h3]; obtain ⟨k, hk⟩ := hodd; rintro ⟨j, hj⟩; omega

/-- The iterated one-term continuation. -/
def znamIter (S : Finset ℕ) : ℕ → Finset ℕ
  | 0 => S
  | n + 1 => insert ((∏ x ∈ znamIter S n, x) + 1) (znamIter S n)

theorem znamIter_spec {S : Finset ℕ} (h : IsZnamEq S) :
    ∀ n, IsZnamEq (znamIter S n) ∧ S ⊆ znamIter S n ∧ (znamIter S n).card = S.card + n := by
  intro n
  induction n with
  | zero => exact ⟨h, subset_rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hz, hsub, hc⟩ := ih
    obtain ⟨hnot, hz'⟩ := znam_ext_one hz
    refine ⟨hz', hsub.trans (Finset.subset_insert _ _), ?_⟩
    show (insert ((∏ x ∈ znamIter S n, x) + 1) (znamIter S n)).card = S.card + (n + 1)
    rw [Finset.card_insert_of_notMem hnot, hc]; rfl

/-- **Infinitely many solutions containing a given one**: an injective family of solutions, all containing `S`. -/
theorem znam_infinite {S : Finset ℕ} (h : IsZnamEq S) :
    ∃ f : ℕ → Finset ℕ, Function.Injective f ∧ ∀ n, IsZnamEq (f n) ∧ S ⊆ f n ∧ (f n).card = S.card + n :=
  ⟨znamIter S, fun m n hmn => by
    have h1 := (znamIter_spec h m).2.2; have h2 := (znamIter_spec h n).2.2
    rw [hmn] at h1; omega, znamIter_spec h⟩

/-- `S ∪ {M − 1}` is a Giuga sequence of value 1 (pairwise coprime). -/
theorem giuga_of_znam {S : Finset ℕ} (h : IsZnamEq S) (h3 : 3 ≤ ∏ x ∈ S, x) :
    (∏ x ∈ S, x) - 1 ∉ S ∧ ((insert ((∏ x ∈ S, x) - 1) S : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime ∧
      IsGiuga (insert ((∏ x ∈ S, x) - 1) S) 1 := by
  set N := ∏ x ∈ S, x with hN
  have hnd : ¬ (N - 1) ∣ N := by
    intro hd
    have h' : (N - 1) ∣ N - (N - 1) := Nat.dvd_sub hd (dvd_refl _)
    rw [show N - (N - 1) = 1 by omega] at h'
    have := Nat.le_of_dvd one_pos h'; omega
  have hnot : N - 1 ∉ S := fun hm => hnd (Finset.dvd_prod_of_mem _ hm)
  refine ⟨hnot, ?_, ?_, ?_⟩
  · refine pairwise_insert_coprime h.2.1 (coprime_of_coprime_prod ?_)
    show Nat.Coprime (N - 1) N
    have : N = (N - 1) + 1 := by omega
    rw [this]; simp
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · omega
    · exact h.1 x hx
  · rw [Finset.sum_insert hnot, Finset.prod_insert hnot, sum_eq_of_znam h, prodQ S, ← hN]
    have hq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq1 : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hq1' : (N : ℚ) - 1 ≠ 0 := by
      have : (3 : ℚ) ≤ N := by exact_mod_cast h3
      linarith
    rw [hq1]
    push_cast
    field_simp
    ring

/-- **Giuga closing by a divisor pair of `M² − 1`** (`giuga_of_znam_pair`): for `d * e = M² − 1`,
`S ∪ {M + d, M + e}` is a Giuga sequence of value 1. -/
theorem giuga_of_znam_pair {S : Finset ℕ} (h : IsZnamEq S) (h2 : 2 ≤ ∏ x ∈ S, x) {d e : ℕ}
    (hde : d * e + 1 = (∏ x ∈ S, x) ^ 2) :
    (∏ x ∈ S, x) + d ∉ S ∧ (∏ x ∈ S, x) + e ∉ S ∧ (∏ x ∈ S, x) + d ≠ (∏ x ∈ S, x) + e ∧
      IsGiuga (insert ((∏ x ∈ S, x) + d) (insert ((∏ x ∈ S, x) + e) S)) 1 := by
  set N := ∏ x ∈ S, x with hN
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hde; nlinarith)
  have he : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hde; nlinarith)
  have hdS : N + d ∉ S := fun hm => by have := le_prod_of_mem h.1 hm; omega
  have heS : N + e ∉ S := fun hm => by have := le_prod_of_mem h.1 hm; omega
  have hne : N + d ≠ N + e := by
    intro h'
    have hde' : d = e := by omega
    subst hde'
    rcases le_or_gt N d with h1 | h1
    · have : N * N ≤ d * d := Nat.mul_le_mul h1 h1
      nlinarith
    · have : (d + 1) * (d + 1) ≤ N * N := Nat.mul_le_mul h1 h1
      nlinarith
  have heS' : N + d ∉ insert (N + e) S := by
    rw [Finset.mem_insert, not_or]; exact ⟨hne, hdS⟩
  refine ⟨hdS, heS, hne, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · omega
    rcases Finset.mem_insert.mp hx with rfl | hx
    · omega
    · exact h.1 x hx
  · rw [Finset.sum_insert heS', Finset.prod_insert heS', Finset.sum_insert heS, Finset.prod_insert heS,
      sum_eq_of_znam h, prodQ S, ← hN]
    have hq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqd : (N : ℚ) + d ≠ 0 := by positivity
    have hqe : (N : ℚ) + e ≠ 0 := by positivity
    have hdeq : (d : ℚ) * e + 1 = (N : ℚ) ^ 2 := by exact_mod_cast hde
    push_cast
    field_simp
    linear_combination (-1 : ℚ) * hdeq

lemma znamIter_prod_succ {S : Finset ℕ} (h : IsZnamEq S) (n : ℕ) :
    ∏ x ∈ znamIter S (n + 1), x = (∏ x ∈ znamIter S n, x + 1) * ∏ x ∈ znamIter S n, x := by
  show ∏ x ∈ insert ((∏ x ∈ znamIter S n, x) + 1) (znamIter S n), x = _
  rw [Finset.prod_insert (znam_ext_one (znamIter_spec h n).1).1]

lemma znamIter_three {S : Finset ℕ} (h : IsZnamEq S) (n : ℕ) : 3 ≤ ∏ x ∈ znamIter S (n + 2), x := by
  have p0 := prod_pos_of (znamIter_spec h n).1.1
  rw [znamIter_prod_succ h (n + 1), znamIter_prod_succ h n]
  generalize ∏ x ∈ znamIter S n, x = P at p0 ⊢
  have q2 : 2 ≤ (P + 1) * P := by nlinarith
  generalize (P + 1) * P = Q at q2 ⊢
  nlinarith

/-- **Infinitely many Giuga sequences containing a given solution** (the BBBG Theorem 4 route: one-term
continuations, then append `M − 1`). -/
theorem giuga_infinite {S : Finset ℕ} (h : IsZnamEq S) :
    ∃ f : ℕ → Finset ℕ, Function.Injective f ∧ ∀ n, IsGiuga (f n) 1 ∧
      ((f n : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime ∧ S ⊆ f n ∧ (f n).card = S.card + n + 3 := by
  refine ⟨fun n => insert ((∏ x ∈ znamIter S (n + 2), x) - 1) (znamIter S (n + 2)), ?_, fun n => ?_⟩
  · intro m n hmn
    have hm := giuga_of_znam (znamIter_spec h (m + 2)).1 (znamIter_three h m)
    have hn := giuga_of_znam (znamIter_spec h (n + 2)).1 (znamIter_three h n)
    have hc : (insert ((∏ x ∈ znamIter S (m + 2), x) - 1) (znamIter S (m + 2))).card =
        (insert ((∏ x ∈ znamIter S (n + 2), x) - 1) (znamIter S (n + 2))).card := by
      simp only at hmn; rw [hmn]
    rw [Finset.card_insert_of_notMem hm.1, Finset.card_insert_of_notMem hn.1,
      (znamIter_spec h (m + 2)).2.2, (znamIter_spec h (n + 2)).2.2] at hc
    omega
  · obtain ⟨hnot, hpw, hg⟩ := giuga_of_znam (znamIter_spec h (n + 2)).1 (znamIter_three h n)
    refine ⟨hg, hpw, (znamIter_spec h (n + 2)).2.1.trans (Finset.subset_insert _ _), ?_⟩
    rw [Finset.card_insert_of_notMem hnot, (znamIter_spec h (n + 2)).2.2]
    omega

end Erdos307.GiugaFamily
