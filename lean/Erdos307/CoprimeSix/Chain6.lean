import Erdos307.CoprimeSix.S1Basic

/-!
# Implicit chains whose added elements are coprime to 6 (V2, 2026-11-28)

`chk6` is the library's `stepCheck` for `Q = {1}`, with the modulus carried as `6 · ∏ dⱼ` instead of
`∏ dⱼ`. The extra factor 6 lets it read off `sⱼ mod 6` for every added element `sⱼ` and `M mod 6` at the
end. `chk6_sound` is `chainAdd_sound` (copied file `Erdos307/CoprimeSix/S1Basic.lean`) with two more conclusions:
every element is coprime to 6, and the final product is `≡ 5 (mod 6)`.

* `chk6_sound`: soundness of the checker.
* `znam_package`: `M P − A P = 1`, pairwise coprime, all odd ⟹ Znám form (proper divisors) and
  `∑ 1/x + 1/∏x = 1`. Properness is automatic for odd sets: `x = ∏_{y≠x} y + 1` would be even.
* `giuga_of_znam_pair` (report Lemma 4): Znám set `S` of value 1, `ab + 1 = M(a + b)` ⟹
  `S ∪ {a, b}` is a Giuga sequence of value 1. `giuga_of_znam_pair'`: the same with
  `M < a, M < b, (a − M)(b − M) = M² − 1`.
* `giuga_ext_two`: the case `d = 2`, `M ≡ 5 (mod 6)`: both new terms are coprime to 6.
-/

namespace Erdos307.CoprimeSix

open Erdos307 Erdos307.S1Swap Finset

lemma coprime_six_iff (s : ℕ) : Nat.Coprime s 6 ↔ Nat.gcd (s % 6) 6 = 1 := by
  unfold Nat.Coprime; rw [Nat.gcd_comm, Nat.gcd_rec]

lemma coprime_six_of_mod {s : ℕ} (h : s % 6 = 1 ∨ s % 6 = 5) : Nat.Coprime s 6 := by
  rw [coprime_six_iff]; rcases h with h | h <;> rw [h] <;> rfl

lemma odd_of_coprime_six {s : ℕ} (h : Nat.Coprime s 6) : s % 2 = 1 := by
  rw [coprime_six_iff] at h
  have : s % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have h2 : s % 2 = s % 6 % 2 := (Nat.mod_mod_of_dvd s (by norm_num : 2 ∣ 6)).symm
  interval_cases hs : s % 6 <;> simp_all

lemma M_one : M ({1} : Finset ℕ) = 1 := by simp [M]
lemma A_one : A ({1} : Finset ℕ) = 1 := by simp [A, M]

/-- **The residue checker with an extra factor 6.** `R` is the modulus (`6 · ∏` of the current and
remaining deviations), `Em` the residue of the implicit product, `lb` a lower bound for it, `d` the
current deviation. -/
def chk6 : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | _, Em, _, d, [] => (d == 1) && (Em % 6 == 5)
  | R, Em, lb, d, d' :: rest =>
    ((Em + d') % d == 0) && (Nat.gcd (Em % d') d' == 1) && (d' != 0) &&
      (Nat.gcd ((((Em + d') % R) / d) % 6) 6 == 1) && Nat.ble (2 * d) (lb + d') &&
      chk6 (R / d) ((Em % (R / d)) * (((Em + d') % R) / d) % (R / d))
        (min capLB (lb * ((lb + d') / d))) d' rest

/-- **Soundness of `chk6`**, with the added set named by `chainAdd`. -/
theorem chk6_sound :
    ∀ (rest : List ℕ) (P : Finset ℕ) (d R Em lb : ℕ),
      Admissible P → 1 ∉ P → (∀ x ∈ P, Nat.Coprime x 6) →
      Dev P {1} = d → 0 < d → R = 6 * (d :: rest).prod →
      Em ≡ A ({1} : Finset ℕ) * M P [MOD R] →
      lb ≤ A ({1} : Finset ℕ) * M P → chk6 R Em lb d rest = true →
      Disjoint P (chainAdd (A ({1} : Finset ℕ) * M P) d rest) ∧
      (chainAdd (A ({1} : Finset ℕ) * M P) d rest).card = rest.length ∧
      Admissible (P ∪ chainAdd (A ({1} : Finset ℕ) * M P) d rest) ∧
      1 ∉ P ∪ chainAdd (A ({1} : Finset ℕ) * M P) d rest ∧
      (∀ x ∈ P ∪ chainAdd (A ({1} : Finset ℕ) * M P) d rest, Nat.Coprime x 6) ∧
      Dev (P ∪ chainAdd (A ({1} : Finset ℕ) * M P) d rest) {1} = 1 ∧
      M (P ∪ chainAdd (A ({1} : Finset ℕ) * M P) d rest) % 6 = 5 := by
  intro rest
  induction rest with
  | nil =>
    intro P d R Em lb hP h1 h6 hdev _ hR hEm _ hchk
    simp only [chk6, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨hd1, hEm6⟩ := hchk
    have hX : chainAdd (A ({1} : Finset ℕ) * M P) d [] = ∅ := rfl
    rw [hX, Finset.union_empty]
    have h6R : 6 ∣ R := hR ▸ dvd_mul_right 6 _
    have hmod : Em % 6 = (A ({1} : Finset ℕ) * M P) % 6 := Nat.ModEq.of_dvd h6R hEm
    rw [A_one, one_mul] at hmod
    exact ⟨Finset.disjoint_empty_right _, by simp, hP, h1, h6, by rw [hdev, hd1]; rfl,
      by rw [← hmod, hEm6]⟩
  | cons d' rest ih =>
    intro P d R Em lb hP h1 h6 hdev hd hR hEm hlb hchk
    simp only [chk6, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Nat.ble_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hi, hii⟩, hd'0⟩, hiii⟩, hiv⟩, hnext⟩ := hchk
    set E := A ({1} : Finset ℕ) * M P with hE
    set Rn := 6 * (d' :: rest).prod with hRn
    have hRdRn : R = d * Rn := by rw [hR, hRn, List.prod_cons, List.prod_cons]; ring
    have hRdiv : R / d = Rn := by rw [hRdRn, Nat.mul_div_cancel_left _ hd]
    have hdR : d ∣ R := ⟨Rn, hRdRn⟩
    have hRnR : Rn ∣ R := ⟨d, by rw [hRdRn]; ring⟩
    have hd'R : d' ∣ R := ⟨d * 6 * rest.prod, by rw [hRdRn, hRn, List.prod_cons]; ring⟩
    have h6Rn : 6 ∣ Rn := ⟨(d' :: rest).prod, rfl⟩
    have hEmd : Em ≡ E [MOD d] := Nat.ModEq.of_dvd hdR hEm
    have hdiv : d ∣ E + d' := by
      apply Nat.dvd_of_mod_eq_zero
      have := (hEmd.add_right d').symm
      unfold Nat.ModEq at this; rw [this]; exact hi
    set s := (E + d') / d with hsdef
    have hs : s * d = E + d' := Nat.div_mul_cancel hdiv
    have hcop : Nat.Coprime d' E := by
      have h' : Em % d' = E % d' := Nat.ModEq.of_dvd hd'R hEm
      rw [h'] at hii
      unfold Nat.Coprime; rw [Nat.gcd_rec]; exact hii
    have hsm : ((Em + d') % R) / d ≡ s [MOD Rn] := by
      have ht : (Em + d') % R ≡ E + d' [MOD R] := (Nat.mod_modEq _ _).trans (hEm.add_right d')
      have htd : d ∣ (Em + d') % R := by
        apply Nat.dvd_of_mod_eq_zero
        have := Nat.ModEq.of_dvd hdR ht
        unfold Nat.ModEq at this; rw [this]; exact Nat.mod_eq_zero_of_dvd hdiv
      have e1 : (Em + d') % R = d * (((Em + d') % R) / d) := (Nat.mul_div_cancel' htd).symm
      have e2 : E + d' = d * s := by rw [mul_comm]; exact hs.symm
      rw [e1, e2] at ht
      rw [hRdRn] at ht ⊢
      exact Nat.ModEq.mul_left_cancel' (c := d) (by omega) ht
    have hsQ : ∀ q ∈ ({1} : Finset ℕ), Nat.Coprime s q := by
      intro q hq; rw [Finset.mem_singleton.mp hq]; exact Nat.coprime_one_right s
    have hcross : ∀ a ∈ P, ∀ b ∈ ({1} : Finset ℕ), Nat.Coprime a b := by
      intro a _ b hb; rw [Finset.mem_singleton.mp hb]; exact Nat.coprime_one_right a
    -- the new element is coprime to 6
    have hs6 : Nat.Coprime s 6 := by
      have h' : (((Em + d') % R) / d) % 6 = s % 6 := Nat.ModEq.of_dvd h6Rn hsm
      rw [h'] at hiii
      exact (coprime_six_iff s).mpr hiii
    have hs1 : 1 < s := by
      have h2 : 2 * d ≤ E + d' := le_trans hiv (by omega)
      rw [← hs] at h2
      have : 2 ≤ s := Nat.le_of_mul_le_mul_right (by rw [mul_comm] at h2; linarith [h2]) hd
      omega
    obtain ⟨hsP, hP', hcross', h1s, hdev', hE'⟩ :=
      implicit_step hP hcross h1 hdev hs hcop hsQ hs1
    have h6' : ∀ x ∈ insert s P, Nat.Coprime x 6 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hs6
      · exact h6 x hx
    obtain ⟨hdis, hcard, hadm, h1X, h6X, hdevX, hmodX⟩ := ih (insert s P) d' Rn
      ((Em % Rn) * (((Em + d') % R) / d) % Rn)
      (min capLB (lb * ((lb + d') / d))) hP' h1s h6' hdev'
      (by omega) hRn
      (by
        rw [hE']
        have hEmRn : Em % Rn ≡ E [MOD Rn] := (Nat.mod_modEq _ _).trans (Nat.ModEq.of_dvd hRnR hEm)
        exact (Nat.mod_modEq _ _).trans (hEmRn.mul hsm))
      (by
        rw [hE']
        refine le_trans (min_le_right _ _) (Nat.mul_le_mul hlb ?_)
        exact Nat.div_le_div_right (by omega))
      (by rw [hRdiv] at hnext; exact hnext)
    rw [hE'] at hdis hcard hadm h1X h6X hdevX hmodX
    have hX : chainAdd E d (d' :: rest) = insert s (chainAdd (E * s) d' rest) := rfl
    have hsX : s ∉ chainAdd (E * s) d' rest :=
      fun h => Finset.disjoint_left.mp hdis (Finset.mem_insert_self s P) h
    rw [hX, Finset.union_insert, ← Finset.insert_union]
    refine ⟨?_, ?_, hadm, h1X, h6X, hdevX, hmodX⟩
    · rw [Finset.disjoint_insert_right]
      exact ⟨hsP, Finset.disjoint_of_subset_left (Finset.subset_insert s P) hdis⟩
    · rw [Finset.card_insert_of_notMem hsX, hcard]
      rfl

/-- **Znám package.** `M P − A P = 1`, `P` pairwise coprime, `1 ∉ P`, every element odd: every element
is `> 1` and a *proper* divisor of the product of the others plus 1, and `∑ 1/x + 1/∏ x = 1`. -/
theorem znam_package {P : Finset ℕ} (hP : Admissible P) (h1 : 1 ∉ P) (hdev : Dev P {1} = 1)
    (hodd : ∀ x ∈ P, x % 2 = 1) :
    (∀ x ∈ P, 1 < x) ∧
    (∀ x ∈ P, x ∣ (∏ y ∈ P.erase x, y) + 1 ∧ x ≠ (∏ y ∈ P.erase x, y) + 1) ∧
    (∑ x ∈ P, (x : ℚ)⁻¹) + (∏ x ∈ P, (x : ℚ))⁻¹ = 1 := by
  have hD : (M P : ℤ) - A P = 1 := by
    have h := hdev; simp only [Dev, M_one, A_one, Nat.cast_one, one_mul] at h; exact h
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have := hP.1 x hx
    have hx1 : x ≠ 1 := fun h => h1 (h ▸ hx)
    omega
  · intro x hx
    set m := ∏ y ∈ P.erase x, y with hm
    have hMx : M P = x * m := by
      unfold M; rw [hm, Finset.mul_prod_erase P (fun y => y) hx]
    have hA : A P = m + ∑ c ∈ P.erase x, ∏ b ∈ P.erase c, b := by
      rw [A_eq hP.1, ← Finset.add_sum_erase P _ hx]
    obtain ⟨k, hk⟩ : x ∣ ∑ c ∈ P.erase x, ∏ b ∈ P.erase c, b := Finset.dvd_sum fun c hc =>
      Finset.dvd_prod_of_mem (fun b => b)
        (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hc).symm, hx⟩)
    refine ⟨?_, ?_⟩
    · have hz : ((m + 1 : ℕ) : ℤ) = (x : ℤ) * ((m : ℤ) - k) := by
        rw [hMx, hA, hk] at hD; push_cast at hD ⊢; linear_combination -hD
      exact Int.natCast_dvd_natCast.mp ⟨_, hz⟩
    · intro h
      have hm2 : m % 2 = 1 := by
        rw [hm, Finset.prod_nat_mod]
        have : ∀ y ∈ P.erase x, y % 2 = 1 := fun y hy => hodd y (Finset.mem_of_mem_erase hy)
        rw [Finset.prod_congr rfl this]; simp
      have hx2 := hodd x hx
      omega
  · have hpos := hP.1
    set N := M P with hNdef
    have hNpos : 0 < N := M_pos hpos
    have hn0 : (N : ℚ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have hMA : (A P : ℚ) = (N : ℚ) - 1 := by
      have : ((N : ℤ) : ℚ) - ((A P : ℤ) : ℚ) = 1 := by exact_mod_cast hD
      push_cast at this; linarith
    have hprodP : (∏ x ∈ P, (x : ℚ)) = N := by simp [hNdef, M]
    rw [sum_inv_eq hpos, ← hNdef, hMA, hprodP]
    field_simp; ring

/-- **Lemma 4 (report).** A Znám set `S` of value 1 with product `M`, and `a, b ∉ S`, `a ≠ b`,
`a b + 1 = M (a + b)` (i.e. `(a − M)(b − M) = M² − 1`): `S ∪ {a, b}` is a Giuga sequence of value 1. -/
theorem giuga_of_znam_pair {S : Finset ℕ} (hpos : ∀ x ∈ S, 1 < x)
    (hZ : (∑ x ∈ S, (x : ℚ)⁻¹) + (∏ x ∈ S, (x : ℚ))⁻¹ = 1) {a b : ℕ}
    (haS : a ∉ S) (hbS : b ∉ S) (hab : a ≠ b) (ha : 1 < a) (hb : 1 < b)
    (hid : a * b + 1 = (∏ x ∈ S, x) * (a + b)) :
    IsGiuga (insert a (insert b S)) 1 := by
  have haS' : a ∉ insert b S := by
    intro h; rcases Finset.mem_insert.mp h with h | h
    · exact hab h
    · exact haS h
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    · exact hpos x hx
  · set Mq := ∏ x ∈ S, (x : ℚ) with hMq
    have hMpos : 0 < Mq := Finset.prod_pos fun x hx => by
      have := hpos x hx; exact_mod_cast (by omega : 0 < x)
    have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have hidq : (a : ℚ) * b + 1 = Mq * (a + b) := by
      have := congrArg (fun n : ℕ => (n : ℚ)) hid
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_prod] at this
      rw [hMq]; exact this
    have key : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ - Mq⁻¹ - (a * (b * Mq))⁻¹ =
        (Mq * (a + b) - (a * b + 1)) / (a * b * Mq) := by
      field_simp; ring
    rw [hidq, sub_self, zero_div] at key
    rw [Finset.sum_insert haS', Finset.sum_insert hbS, Finset.prod_insert haS',
      Finset.prod_insert hbS]
    push_cast
    linarith

/-- Lemma 4 in the report's form: `M < a`, `M < b`, `(a − M)(b − M) = M² − 1`, `a ≠ b`. -/
theorem giuga_of_znam_pair' {S : Finset ℕ} (hpos : ∀ x ∈ S, 1 < x)
    (hZ : (∑ x ∈ S, (x : ℚ)⁻¹) + (∏ x ∈ S, (x : ℚ))⁻¹ = 1) {a b : ℕ}
    (ha : (∏ x ∈ S, x) < a) (hb : (∏ x ∈ S, x) < b) (hab : a ≠ b)
    (hid : (a - ∏ x ∈ S, x) * (b - ∏ x ∈ S, x) = (∏ x ∈ S, x) ^ 2 - 1) :
    IsGiuga (insert a (insert b S)) 1 := by
  set M := ∏ x ∈ S, x with hM
  have hMpos : 0 < M := Finset.prod_pos fun x hx => by have := hpos x hx; omega
  have hle : ∀ x ∈ S, x ≤ M := fun x hx => Nat.le_of_dvd hMpos (Finset.dvd_prod_of_mem _ hx)
  have haS : a ∉ S := fun h => by have := hle a h; omega
  have hbS : b ∉ S := fun h => by have := hle b h; omega
  refine giuga_of_znam_pair hpos hZ haS hbS hab (by omega) (by omega) ?_
  have hz : ((a - M : ℕ) : ℤ) * ((b - M : ℕ) : ℤ) = ((M ^ 2 - 1 : ℕ) : ℤ) := by exact_mod_cast hid
  have hM1 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hMpos
  rw [Nat.cast_sub ha.le, Nat.cast_sub hb.le, Nat.cast_sub hM1] at hz
  have : ((a * b + 1 : ℕ) : ℤ) = ((M * (a + b) : ℕ) : ℤ) := by
    push_cast at hz ⊢; linear_combination hz
  exact_mod_cast this

/-- **The case `d = 2`.** A Znám set of value 1 whose product `M` is `≡ 5 (mod 6)` extends by
`a = M + 2`, `b = M + (M² − 1)/2` to a Giuga sequence of value 1; both new terms are coprime to 6. -/
theorem giuga_ext_two {S : Finset ℕ} (hpos : ∀ x ∈ S, 1 < x)
    (hZ : (∑ x ∈ S, (x : ℚ)⁻¹) + (∏ x ∈ S, (x : ℚ))⁻¹ = 1)
    (hM6 : (∏ x ∈ S, x) % 6 = 5) :
    (∏ x ∈ S, x) + 2 ∉ S ∧ (∏ x ∈ S, x) + ((∏ x ∈ S, x) ^ 2 - 1) / 2 ∉ S ∧
    (∏ x ∈ S, x) + 2 ≠ (∏ x ∈ S, x) + ((∏ x ∈ S, x) ^ 2 - 1) / 2 ∧
    IsGiuga (insert ((∏ x ∈ S, x) + 2) (insert ((∏ x ∈ S, x) + ((∏ x ∈ S, x) ^ 2 - 1) / 2) S)) 1 ∧
    Nat.Coprime ((∏ x ∈ S, x) + 2) 6 ∧
    Nat.Coprime ((∏ x ∈ S, x) + ((∏ x ∈ S, x) ^ 2 - 1) / 2) 6 := by
  set M := ∏ x ∈ S, x with hM
  obtain ⟨k, hk⟩ : ∃ k, M = 6 * k + 5 := ⟨M / 6, by omega⟩
  have hMM : M ^ 2 = 12 * (3 * k * k + 5 * k + 2) + 1 := by rw [hk]; ring
  have hX : (M ^ 2 - 1) / 2 = 6 * (3 * k * k + 5 * k + 2) := by
    rw [hMM]; generalize 3 * k * k + 5 * k + 2 = X; omega
  rw [hX]
  generalize hXdef : 3 * k * k + 5 * k + 2 = X at hMM ⊢
  have hX2 : 2 ≤ X := by omega
  have hMpos : 0 < M := by omega
  have hle : ∀ x ∈ S, x ≤ M := fun x hx => Nat.le_of_dvd hMpos (Finset.dvd_prod_of_mem _ hx)
  have haS : M + 2 ∉ S := fun h => by have := hle _ h; omega
  have hbS : M + 6 * X ∉ S := fun h => by have := hle _ h; omega
  have hab : M + 2 ≠ M + 6 * X := by omega
  refine ⟨haS, hbS, hab, ?_, ?_, ?_⟩
  · refine giuga_of_znam_pair hpos hZ haS hbS hab (by omega) (by omega) ?_
    have : (((M + 2) * (M + 6 * X) + 1 : ℕ) : ℤ) = ((M * (M + 2 + (M + 6 * X)) : ℕ) : ℤ) := by
      have hz : ((M ^ 2 : ℕ) : ℤ) = ((12 * X + 1 : ℕ) : ℤ) := by exact_mod_cast hMM
      push_cast at hz ⊢; linear_combination -hz
    exact_mod_cast this
  · exact coprime_six_of_mod (Or.inl (by omega))
  · exact coprime_six_of_mod (Or.inr (by omega))

end Erdos307.CoprimeSix
