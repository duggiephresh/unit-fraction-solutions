import Mathlib
import Erdos307.ValueTwo

/-!
# Length congruences for all-odd Giuga sequences and Znám solutions

Theorem 1 (general value `v`): if every element of the finite set `S` is odd and
`∑_{x ∈ S} N / x = v * N + 1` with `N = ∏ S`, then `S.card ≡ v + 1 (mod 8)`.
For `v = 1` (Giuga sequences of value 1): `S.card % 8 = 2`.

Theorem 2 (Znám): if every element of `S` is odd and `∑_{x ∈ S} N / x + 1 = N`,
then `S.card % 8 = 0`.

Pairwise coprimality is not assumed: it follows from the equation (each `x` divides
`N / x ∓ 1`). Neither is `1 < x` needed.

Proof: (i) Jacobi symbols + quadratic reciprocity give the number `a` of elements
`≡ 3 (mod 4)` modulo 4; (ii) a mod 8 computation gives `card ≡ v + 2a + (-1)^a`
(resp. `1 - (-1)^a + 2a`); combine.
-/

open Finset

namespace Erdos307.OddLength

/-- Number of elements `≡ 3 (mod 4)`. -/
def cnt3 (S : Finset ℕ) : ℕ := (S.filter (fun x => x % 4 = 3)).card

/-- `(-1)^(a(a-1)/2)` written by cases on `a mod 4`. -/
def sgn4 (a : ℕ) : ℤ := if a % 4 < 2 then 1 else -1

lemma cnt3_insert {z : ℕ} {S : Finset ℕ} (hz : z ∉ S) :
    cnt3 (insert z S) = if z % 4 = 3 then cnt3 S + 1 else cnt3 S := by
  unfold cnt3
  rw [filter_insert]
  split_ifs with h
  · exact card_insert_of_notMem (fun hm => hz (mem_filter.mp hm).1)
  · rfl

lemma sgn4_succ (a : ℕ) : (-1 : ℤ) ^ a * sgn4 a = sgn4 (a + 1) := by
  have h4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · rw [Even.neg_one_pow (Nat.even_iff.mpr (by omega)), sgn4, sgn4, if_pos (by omega),
      if_pos (by omega)]; norm_num
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), sgn4, sgn4, if_pos (by omega),
      if_neg (by omega)]; norm_num
  · rw [Even.neg_one_pow (Nat.even_iff.mpr (by omega)), sgn4, sgn4, if_neg (by omega),
      if_neg (by omega)]; norm_num
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), sgn4, sgn4, if_neg (by omega),
      if_pos (by omega)]; norm_num

/-! ## Jacobi-symbol step -/

lemma jac_prod_left (s : Finset ℕ) (b : ℕ) :
    jacobiSym ((∏ y ∈ s, y : ℕ) : ℤ) b = ∏ y ∈ s, jacobiSym (y : ℤ) b := by
  induction s using Finset.induction_on with
  | empty => simp [jacobiSym.one_left]
  | insert z s hz ih =>
    rw [prod_insert hz, prod_insert hz, Nat.cast_mul, jacobiSym.mul_left, ih]

lemma chi4_prod (s : Finset ℕ) (hodd : ∀ x ∈ s, Odd x) :
    ∏ y ∈ s, ZMod.χ₄ (y : ZMod 4) = (-1) ^ cnt3 s := by
  induction s using Finset.induction_on with
  | empty => simp [cnt3]
  | insert z s hz ih =>
    rw [prod_insert hz, ih (fun x hx => hodd x (mem_insert_of_mem hx)), cnt3_insert hz]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp (hodd z (mem_insert_self z s))) with h | h
    · rw [ZMod.χ₄_nat_one_mod_four h, if_neg (by omega), one_mul]
    · rw [ZMod.χ₄_nat_three_mod_four h, if_pos h, pow_succ, mul_comm]

lemma qr_prod (z : ℕ) (hz : Odd z) (s : Finset ℕ) (hodd : ∀ x ∈ s, Odd x) :
    ∏ y ∈ s, qrSign z y = if z % 4 = 3 then (-1) ^ cnt3 s else 1 := by
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hz) with h | h
  · rw [if_neg (by omega)]
    refine prod_eq_one (fun y _ => ?_)
    rw [qrSign, ZMod.χ₄_nat_one_mod_four h, jacobiSym.one_left]
  · rw [if_pos h, ← chi4_prod s hodd]
    refine prod_congr rfl (fun y hy => ?_)
    rw [qrSign, ZMod.χ₄_nat_three_mod_four h, jacobiSym.at_neg_one (hodd y hy)]

/-- The double product of Jacobi symbols over ordered pairs of distinct elements. -/
lemma pair_prod (S : Finset ℕ) (hodd : ∀ x ∈ S, Odd x)
    (hcop : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) :
    ∏ x ∈ S, ∏ y ∈ S.erase x, jacobiSym (y : ℤ) x = sgn4 (cnt3 S) := by
  induction S using Finset.induction_on with
  | empty => simp [sgn4, cnt3]
  | insert z S hz ih =>
    have hoddS : ∀ x ∈ S, Odd x := fun x hx => hodd x (mem_insert_of_mem hx)
    have hcopS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y := fun x hx y hy hxy =>
      hcop x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy
    have hzo : Odd z := hodd z (mem_insert_self z S)
    have h1 : ∏ x ∈ insert z S, ∏ y ∈ (insert z S).erase x, jacobiSym (y : ℤ) x =
        (∏ y ∈ S, qrSign z y) * ∏ x ∈ S, ∏ y ∈ S.erase x, jacobiSym (y : ℤ) x := by
      rw [prod_insert hz, erase_insert hz]
      have h2 : ∀ x ∈ S, ∏ y ∈ (insert z S).erase x, jacobiSym (y : ℤ) x =
          jacobiSym (z : ℤ) x * ∏ y ∈ S.erase x, jacobiSym (y : ℤ) x := by
        intro x hx
        have hne : z ≠ x := fun h => hz (h ▸ hx)
        rw [erase_insert_of_ne hne, prod_insert (fun h => hz (mem_of_mem_erase h))]
      rw [prod_congr rfl h2, prod_mul_distrib, ← mul_assoc, ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl (fun y hy => ?_)
      have hne : z ≠ y := fun h => hz (h ▸ hy)
      have hc : Int.gcd (z : ℤ) (y : ℤ) = 1 := by
        rw [Int.gcd_natCast_natCast]
        exact hcop z (mem_insert_self z S) y (mem_insert_of_mem hy) hne
      rw [jacobiSym.quadratic_reciprocity' (hoddS y hy) hzo, mul_assoc, ← sq,
        jacobiSym.sq_one hc, mul_one]
    rw [h1, ih hoddS hcopS, qr_prod z hzo S hoddS, cnt3_insert hz]
    split_ifs
    · exact sgn4_succ _
    · exact one_mul _

/-! ## From the equation to residues -/

lemma prod_eq_mul_erase {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) :
    ∏ y ∈ S, y = x * ∏ y ∈ S.erase x, y := (mul_prod_erase S (fun y => y) hx).symm

lemma sum_split {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) :
    ∃ k, ∑ y ∈ S, ∏ w ∈ S.erase y, w = (∏ w ∈ S.erase x, w) + x * k := by
  rw [← add_sum_erase S _ hx]
  obtain ⟨k, hk⟩ : x ∣ ∑ y ∈ S.erase x, ∏ w ∈ S.erase y, w := by
    refine dvd_sum (fun y hy => ?_)
    exact dvd_prod_of_mem (fun w => w) (mem_erase.mpr ⟨fun h => (ne_of_mem_erase hy) h.symm, hx⟩)
  exact ⟨k, by rw [hk]⟩

lemma res_giuga {S : Finset ℕ} {v : ℕ}
    (hE : ∑ y ∈ S, ∏ w ∈ S.erase y, w = v * ∏ w ∈ S, w + 1) {x : ℕ} (hx : x ∈ S) :
    ∃ c : ℤ, ((∏ w ∈ S.erase x, w : ℕ) : ℤ) = 1 + x * c := by
  obtain ⟨k, hk⟩ := sum_split hx
  rw [hk, prod_eq_mul_erase hx] at hE
  refine ⟨v * (∏ w ∈ S.erase x, w : ℕ) - k, ?_⟩
  have : ((∏ w ∈ S.erase x, w : ℕ) : ℤ) + x * k = v * (x * (∏ w ∈ S.erase x, w : ℕ)) + 1 := by
    exact_mod_cast hE
  linear_combination this

lemma res_znam {S : Finset ℕ}
    (hE : ∑ y ∈ S, ∏ w ∈ S.erase y, w + 1 = ∏ w ∈ S, w) {x : ℕ} (hx : x ∈ S) :
    ∃ c : ℤ, ((∏ w ∈ S.erase x, w : ℕ) : ℤ) = -1 + x * c := by
  obtain ⟨k, hk⟩ := sum_split hx
  rw [hk, prod_eq_mul_erase hx] at hE
  refine ⟨(∏ w ∈ S.erase x, w : ℕ) - k, ?_⟩
  have : ((∏ w ∈ S.erase x, w : ℕ) : ℤ) + x * k + 1 = x * (∏ w ∈ S.erase x, w : ℕ) := by
    exact_mod_cast hE
  linear_combination this

/-- Pairwise coprimality follows from the residue condition. -/
lemma cop_of_res (r : ℤ) (hr : r = 1 ∨ r = -1) {S : Finset ℕ}
    (hres : ∀ x ∈ S, ∃ c : ℤ, ((∏ w ∈ S.erase x, w : ℕ) : ℤ) = r + x * c) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y := by
  intro x hx y hy hxy
  obtain ⟨c, hc⟩ := hres x hx
  have hr2 : r * r = 1 := by rcases hr with rfl | rfl <;> norm_num
  have hcp : Nat.Coprime x (∏ w ∈ S.erase x, w) := by
    rw [← Nat.isCoprime_iff_coprime]
    exact ⟨-c * r, r, by linear_combination r * hc + hr2⟩
  exact hcp.coprime_dvd_right (dvd_prod_of_mem (fun w => w) (mem_erase.mpr ⟨fun h => hxy h.symm, hy⟩))

lemma jac_of_res (r : ℤ) {S : Finset ℕ}
    (hres : ∀ x ∈ S, ∃ c : ℤ, ((∏ w ∈ S.erase x, w : ℕ) : ℤ) = r + x * c) {x : ℕ} (hx : x ∈ S) :
    ∏ y ∈ S.erase x, jacobiSym (y : ℤ) x = jacobiSym r x := by
  obtain ⟨c, hc⟩ := hres x hx
  rw [← jac_prod_left, hc]
  exact jacobiSym.mod_left' (by rw [Int.add_mul_emod_self_left])

lemma jacobi_step (r : ℤ) (hr : r = 1 ∨ r = -1) (S : Finset ℕ) (hodd : ∀ x ∈ S, Odd x)
    (hres : ∀ x ∈ S, ∃ c : ℤ, ((∏ w ∈ S.erase x, w : ℕ) : ℤ) = r + x * c) :
    sgn4 (cnt3 S) = ∏ x ∈ S, jacobiSym r x := by
  rw [← pair_prod S hodd (cop_of_res r hr hres)]
  exact prod_congr rfl (fun x hx => jac_of_res r hres hx)

/-- Jacobi step, Giuga form: the number of elements `≡ 3 (mod 4)` is `≡ 0, 1 (mod 4)`. -/
theorem giuga_cnt3 (S : Finset ℕ) (v : ℕ) (hodd : ∀ x ∈ S, Odd x)
    (hE : ∑ y ∈ S, ∏ w ∈ S.erase y, w = v * ∏ w ∈ S, w + 1) : cnt3 S % 4 < 2 := by
  have h := jacobi_step 1 (Or.inl rfl) S hodd (fun x hx => res_giuga hE hx)
  simp only [jacobiSym.one_left, prod_const_one] at h
  by_contra hc
  rw [sgn4, if_neg hc] at h
  norm_num at h

/-- Jacobi step, Znám form: the number of elements `≡ 3 (mod 4)` is `≡ 0, 3 (mod 4)`. -/
theorem znam_cnt3 (S : Finset ℕ) (hodd : ∀ x ∈ S, Odd x)
    (hE : ∑ y ∈ S, ∏ w ∈ S.erase y, w + 1 = ∏ w ∈ S, w) :
    cnt3 S % 4 = 0 ∨ cnt3 S % 4 = 3 := by
  have h := jacobi_step (-1) (Or.inr rfl) S hodd (fun x hx => res_znam hE hx)
  rw [prod_congr rfl (fun x hx => jacobiSym.at_neg_one (hodd x hx)), chi4_prod S hodd] at h
  have h4 : cnt3 S % 4 = 0 ∨ cnt3 S % 4 = 1 ∨ cnt3 S % 4 = 2 ∨ cnt3 S % 4 = 3 := by omega
  rcases h4 with h' | h' | h' | h'
  · exact Or.inl h'
  · rw [sgn4, if_pos (by omega), Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))] at h
    norm_num at h
  · rw [sgn4, if_neg (by omega), Even.neg_one_pow (Nat.even_iff.mpr (by omega))] at h
    norm_num at h
  · exact Or.inr h'

/-! ## Mod 8 step -/

lemma sq_mod8 (x : ℕ) (hx : Odd x) : (x : ZMod 8) * x = 1 := by
  have h : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by
    have := Nat.odd_iff.mp hx; omega
  rw [← ZMod.natCast_mod x 8]
  rcases h with h | h | h | h <;> rw [h] <;> decide

lemma odd_prod (S : Finset ℕ) (hodd : ∀ x ∈ S, Odd x) : Odd (∏ x ∈ S, x) :=
  Finset.prod_induction (fun x => x) Odd (fun _ _ ha hb => ha.mul hb) odd_one hodd

/-- Invariant: `N ≡ (-1)^a (mod 4)` and `T - N ≡ card + 6a - (-1)^a (mod 8)`. -/
lemma mod8_inv (S : Finset ℕ) (hodd : ∀ x ∈ S, Odd x) :
    (∃ k : ZMod 8, ((∏ x ∈ S, x : ℕ) : ZMod 8) = (-1) ^ cnt3 S + 4 * k) ∧
    ((∑ x ∈ S, x : ℕ) : ZMod 8) - ((∏ x ∈ S, x : ℕ) : ZMod 8) =
      (S.card : ZMod 8) + 6 * (cnt3 S : ZMod 8) - (-1) ^ cnt3 S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨⟨0, by simp [cnt3]⟩, by simp [cnt3]⟩
  | insert z S hz ih =>
    obtain ⟨⟨k, hk⟩, hT⟩ := ih (fun x hx => hodd x (mem_insert_of_mem hx))
    have hzo := Nat.odd_iff.mp (hodd z (mem_insert_self z S))
    rw [prod_insert hz, sum_insert hz, card_insert_of_notMem hz, cnt3_insert hz]
    have hs := neg_one_pow_eq_or (ZMod 8) (cnt3 S)
    generalize ∏ x ∈ S, x = N at hk hT ⊢
    generalize ∑ x ∈ S, x = T at hT ⊢
    generalize S.card = m at hT ⊢
    generalize cnt3 S = a at hs hk hT ⊢
    have h8 : (8 : ZMod 8) = 0 := by decide
    rcases Nat.odd_mod_four_iff.mp hzo with h | h
    · rw [if_neg (by omega)]
      obtain ⟨j, rfl⟩ : ∃ j, z = 4 * j + 1 := ⟨z / 4, by omega⟩
      push_cast
      rw [hk] at hT ⊢
      generalize ((-1 : ZMod 8)) ^ a = s at hs hT ⊢
      refine ⟨⟨s * (j : ZMod 8) + k + 4 * k * j, by ring⟩, ?_⟩
      rcases hs with rfl | rfl
      · linear_combination hT + (-2 * (j : ZMod 8) * k) * h8
      · linear_combination hT + ((j : ZMod 8) - 2 * j * k) * h8
    · rw [if_pos h]
      obtain ⟨j, rfl⟩ : ∃ j, z = 4 * j + 3 := ⟨z / 4, by omega⟩
      push_cast
      rw [hk] at hT ⊢
      rw [pow_succ]
      generalize ((-1 : ZMod 8)) ^ a = s at hs hT ⊢
      refine ⟨⟨s + (j : ZMod 8) * s + 3 * k + 4 * j * k, by ring⟩, ?_⟩
      rcases hs with rfl | rfl
      · linear_combination hT + (-2 * (j : ZMod 8) * k - k - 1) * h8
      · linear_combination hT + ((j : ZMod 8) - 2 * j * k - k) * h8

lemma sum_erase_mod8 (S : Finset ℕ) (hodd : ∀ x ∈ S, Odd x) :
    ∑ y ∈ S, ((∏ w ∈ S.erase y, w : ℕ) : ZMod 8) =
      ((∏ w ∈ S, w : ℕ) : ZMod 8) * ((∑ w ∈ S, w : ℕ) : ZMod 8) := by
  rw [Nat.cast_sum, mul_sum]
  refine sum_congr rfl (fun y hy => ?_)
  have hsq := sq_mod8 y (hodd y hy)
  rw [prod_eq_mul_erase hy, Nat.cast_mul]
  linear_combination (-((∏ w ∈ S.erase y, w : ℕ) : ZMod 8)) * hsq

/-! ## Main theorems -/

/-- **Theorem 1 (general value, product-of-the-others form).** -/
theorem odd_giuga_core (S : Finset ℕ) (v : ℕ) (hodd : ∀ x ∈ S, Odd x)
    (hE : ∑ x ∈ S, ∏ y ∈ S.erase x, y = v * ∏ y ∈ S, y + 1) :
    S.card % 8 = (v + 1) % 8 := by
  have ha := giuga_cnt3 S v hodd hE
  obtain ⟨-, hT⟩ := mod8_inv S hodd
  have hNT := sum_erase_mod8 S hodd
  have hc := congrArg (Nat.cast : ℕ → ZMod 8) hE
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sum] at hc
  rw [hc] at hNT
  have hN2 := sq_mod8 _ (odd_prod S hodd)
  have h8 : (8 : ZMod 8) = 0 := by decide
  generalize ((∏ w ∈ S, w : ℕ) : ZMod 8) = N at hT hNT hN2
  generalize ((∑ w ∈ S, w : ℕ) : ZMod 8) = T at hT hNT
  have hT1 : T = v + N := by linear_combination N * hNT.symm - (T - v) * hN2
  have h1 : (v : ZMod 8) = S.card + 6 * (cnt3 S : ZMod 8) - (-1) ^ cnt3 S := by
    rw [← hT, hT1]; ring
  have hm : (S.card : ZMod 8) = ((v + 1 : ℕ) : ZMod 8) := by
    push_cast
    rcases (show cnt3 S % 4 = 0 ∨ cnt3 S % 4 = 1 by omega) with h | h
    · obtain ⟨t, ht⟩ : ∃ t, cnt3 S = 4 * t := ⟨cnt3 S / 4, by omega⟩
      rw [ht, Even.neg_one_pow ⟨2 * t, by ring⟩] at h1
      push_cast at h1
      linear_combination -h1 - 3 * (t : ZMod 8) * h8
    · obtain ⟨t, ht⟩ : ∃ t, cnt3 S = 4 * t + 1 := ⟨cnt3 S / 4, by omega⟩
      rw [ht, Odd.neg_one_pow ⟨2 * t, by ring⟩] at h1
      push_cast at h1
      linear_combination -h1 - (3 * (t : ZMod 8) + 1) * h8
  exact (ZMod.natCast_eq_natCast_iff' _ _ 8).mp hm

/-- **Theorem 2 (odd Znám, product-of-the-others form).** -/
theorem odd_znam_core (S : Finset ℕ) (hodd : ∀ x ∈ S, Odd x)
    (hE : ∑ x ∈ S, ∏ y ∈ S.erase x, y + 1 = ∏ y ∈ S, y) :
    S.card % 8 = 0 := by
  have ha := znam_cnt3 S hodd hE
  obtain ⟨⟨k, hk⟩, hT⟩ := mod8_inv S hodd
  have hNT := sum_erase_mod8 S hodd
  have hc := congrArg (Nat.cast : ℕ → ZMod 8) hE
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum, hNT] at hc
  have hN2 := sq_mod8 _ (odd_prod S hodd)
  have h8 : (8 : ZMod 8) = 0 := by decide
  generalize ((∏ w ∈ S, w : ℕ) : ZMod 8) = N at hT hc hN2 hk
  generalize ((∑ w ∈ S, w : ℕ) : ZMod 8) = T at hT hc
  have hT1 : T = 1 - N := by linear_combination N * hc - (T - 1) * hN2
  have h1 : (1 : ZMod 8) - 2 * N = S.card + 6 * (cnt3 S : ZMod 8) - (-1) ^ cnt3 S := by
    rw [← hT, hT1]; ring
  have hm : (S.card : ZMod 8) = ((0 : ℕ) : ZMod 8) := by
    push_cast
    rcases ha with h | h
    · obtain ⟨t, ht⟩ : ∃ t, cnt3 S = 4 * t := ⟨cnt3 S / 4, by omega⟩
      rw [ht, Even.neg_one_pow ⟨2 * t, by ring⟩] at h1 hk
      push_cast at h1
      linear_combination -h1 - 2 * hk + (-3 * (t : ZMod 8) - k) * h8
    · obtain ⟨t, ht⟩ : ∃ t, cnt3 S = 4 * t + 3 := ⟨cnt3 S / 4, by omega⟩
      rw [ht, Odd.neg_one_pow ⟨2 * t + 1, by ring⟩] at h1 hk
      push_cast at h1
      linear_combination -h1 - 2 * hk + (-2 - 3 * (t : ZMod 8) - k) * h8
  exact (ZMod.natCast_eq_natCast_iff' _ _ 8).mp hm

lemma div_eq_erase {S : Finset ℕ} (hodd : ∀ x ∈ S, Odd x) {x : ℕ} (hx : x ∈ S) :
    (∏ y ∈ S, y) / x = ∏ y ∈ S.erase x, y := by
  rw [prod_eq_mul_erase hx, Nat.mul_div_cancel_left _ (hodd x hx).pos]

/-- **Theorem 1, general value `v`.** All terms odd and `∑ N/x = v N + 1` (`N = ∏ S`)
imply `|S| ≡ v + 1 (mod 8)`. No coprimality hypothesis is needed. -/
theorem odd_giuga_value_card_mod_eight (S : Finset ℕ) (v : ℕ) (hodd : ∀ x ∈ S, Odd x)
    (hE : ∑ x ∈ S, (∏ y ∈ S, y) / x = v * ∏ y ∈ S, y + 1) :
    S.card % 8 = (v + 1) % 8 := by
  refine odd_giuga_core S v hodd ?_
  rw [← hE]
  exact sum_congr rfl (fun x hx => (div_eq_erase hodd hx).symm)

/-- **Theorem 1 (odd Giuga, value 1).** -/
theorem odd_giuga_card_mod_eight (S : Finset ℕ) (hodd : ∀ x ∈ S, Odd x)
    (hE : ∑ x ∈ S, (∏ y ∈ S, y) / x = ∏ y ∈ S, y + 1) :
    S.card % 8 = 2 := by
  have := odd_giuga_value_card_mod_eight S 1 hodd (by rw [one_mul]; exact hE)
  simpa using this

/-- **Theorem 2 (odd Znám).** -/
theorem odd_znam_card_mod_eight (S : Finset ℕ) (hodd : ∀ x ∈ S, Odd x)
    (hE : ∑ x ∈ S, (∏ y ∈ S, y) / x + 1 = ∏ y ∈ S, y) :
    S.card % 8 = 0 := by
  refine odd_znam_core S hodd ?_
  rw [← hE]
  congr 1
  exact sum_congr rfl (fun x hx => (div_eq_erase hodd hx).symm)

/-! ## Rational forms and the library's `IsGiuga` -/

lemma inv_mul_prod {S : Finset ℕ} (hodd : ∀ x ∈ S, Odd x) {x : ℕ} (hx : x ∈ S) :
    (x : ℚ)⁻¹ * ∏ y ∈ S, (y : ℚ) = ∏ y ∈ S.erase x, (y : ℚ) := by
  have hx0 : (x : ℚ) ≠ 0 := by exact_mod_cast (hodd x hx).pos.ne'
  rw [← mul_prod_erase S (fun y => (y : ℚ)) hx, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]

lemma prod_ne_zero_q {S : Finset ℕ} (hodd : ∀ x ∈ S, Odd x) : ∏ y ∈ S, (y : ℚ) ≠ 0 :=
  prod_ne_zero_iff.mpr (fun x hx => by exact_mod_cast (hodd x hx).pos.ne')

/-- **Theorem 1 for the library's `Erdos307.IsGiuga S 1`.** -/
theorem isGiuga_one_odd_card_mod_eight (S : Finset ℕ) (hG : Erdos307.IsGiuga S 1)
    (hodd : ∀ x ∈ S, Odd x) : S.card % 8 = 2 := by
  have hN0 := prod_ne_zero_q hodd
  have hq : ∑ x ∈ S, ∏ y ∈ S.erase x, (y : ℚ) = 1 * ∏ y ∈ S, (y : ℚ) + 1 := by
    calc ∑ x ∈ S, ∏ y ∈ S.erase x, (y : ℚ)
        = ∑ x ∈ S, (x : ℚ)⁻¹ * ∏ y ∈ S, (y : ℚ) :=
          sum_congr rfl (fun x hx => (inv_mul_prod hodd hx).symm)
      _ = ((∑ x ∈ S, (x : ℚ)⁻¹ - (∏ y ∈ S, (y : ℚ))⁻¹) + (∏ y ∈ S, (y : ℚ))⁻¹) *
            ∏ y ∈ S, (y : ℚ) := by rw [← sum_mul]; ring
      _ = 1 * ∏ y ∈ S, (y : ℚ) + 1 := by
          rw [hG.2, add_mul, inv_mul_cancel₀ hN0]; push_cast; ring
  have hE : ∑ x ∈ S, ∏ y ∈ S.erase x, y = 1 * ∏ y ∈ S, y + 1 := by
    apply Nat.cast_injective (R := ℚ); push_cast; exact hq
  have := odd_giuga_core S 1 hodd hE
  simpa using this

/-- **Theorem 2, rational form** `∑ 1/x + 1/∏ x = 1`. -/
theorem odd_znam_rat_card_mod_eight (S : Finset ℕ) (hodd : ∀ x ∈ S, Odd x)
    (hZ : (∑ x ∈ S, (x : ℚ)⁻¹) + (∏ x ∈ S, (x : ℚ))⁻¹ = 1) : S.card % 8 = 0 := by
  have hN0 := prod_ne_zero_q hodd
  have hq : ∑ x ∈ S, ∏ y ∈ S.erase x, (y : ℚ) + 1 = ∏ y ∈ S, (y : ℚ) := by
    calc ∑ x ∈ S, ∏ y ∈ S.erase x, (y : ℚ) + 1
        = ∑ x ∈ S, (x : ℚ)⁻¹ * ∏ y ∈ S, (y : ℚ) + 1 := by
          rw [sum_congr rfl (fun x hx => (inv_mul_prod hodd hx).symm)]
      _ = ((∑ x ∈ S, (x : ℚ)⁻¹) + (∏ y ∈ S, (y : ℚ))⁻¹) * ∏ y ∈ S, (y : ℚ) := by
          rw [add_mul, sum_mul, inv_mul_cancel₀ hN0]
      _ = ∏ y ∈ S, (y : ℚ) := by rw [hZ, one_mul]
  have hE : ∑ x ∈ S, ∏ y ∈ S.erase x, y + 1 = ∏ y ∈ S, y := by
    apply Nat.cast_injective (R := ℚ); push_cast; exact hq
  exact odd_znam_core S hodd hE

/-! ## Corollaries -/

/-- No all-odd Giuga sequence of value 1 has 14 or 22 terms. -/
theorem odd_giuga_card_ne_14_22 (S : Finset ℕ) (hG : Erdos307.IsGiuga S 1)
    (hodd : ∀ x ∈ S, Odd x) : S.card ≠ 14 ∧ S.card ≠ 22 := by
  have := isGiuga_one_odd_card_mod_eight S hG hodd
  omega

/-- No all-odd Znám solution (`∑ 1/x + 1/∏ x = 1`) has 12 or 20 terms. -/
theorem odd_znam_card_ne_12_20 (S : Finset ℕ) (hodd : ∀ x ∈ S, Odd x)
    (hZ : (∑ x ∈ S, (x : ℚ)⁻¹) + (∏ x ∈ S, (x : ℚ))⁻¹ = 1) :
    S.card ≠ 12 ∧ S.card ≠ 20 := by
  have := odd_znam_rat_card_mod_eight S hodd hZ
  omega

/-- Same, integer form. -/
theorem odd_znam_card_ne_12_20' (S : Finset ℕ) (hodd : ∀ x ∈ S, Odd x)
    (hE : ∑ x ∈ S, (∏ y ∈ S, y) / x + 1 = ∏ y ∈ S, y) :
    S.card ≠ 12 ∧ S.card ≠ 20 := by
  have := odd_znam_card_mod_eight S hodd hE
  omega

/-- Sanity: the published sizes (26-term odd Giuga sequence `GiugaOdd.odd_giuga_sequence`,
24-term odd Znám solutions `ZnamOdd.odd_znam_solution`) are consistent with the theorems. -/
theorem published_sizes_consistent : 26 % 8 = 2 ∧ 24 % 8 = 0 := by decide

end Erdos307.OddLength
