import Erdos307.ValueTwo

/-!
# Block swap on a one-sided implicit chain (S1, 2026-11-27)

The library's `stepCheck` (Q = {1}) never names the added elements. Here `chainAdd E d rest` names them as
a function of `E = A(Q)·M(P)`, the first deviation `d` and the remaining deviations only. So two seeds with
the same product and the same deviation, followed by the same passing chain, receive the *same* added set `X`.
Appending `M − 1` (as in `value_two_package`) gives two Giuga sequences of value 1 with the same product.

* `chainAdd_sound`: `stepCheck_sound_sub` with the added set made explicit (plus its cardinality).
* `giuga_of_dev_one`: `M P − A P = 1` ⟹ `insert (M P − 1) P` is a Giuga sequence of value 1.
* `swap_pair`: the two-seed statement.
-/

namespace Erdos307.GiugaFamily

open Erdos307 Finset

/-- The elements added by an implicit chain: `s = (E + d')/d`, then continue from `E·s`, `d'`. -/
def chainAdd : ℕ → ℕ → List ℕ → Finset ℕ
  | _, _, [] => ∅
  | E, d, d' :: rest => insert ((E + d') / d) (chainAdd (E * ((E + d') / d)) d' rest)

/-- `stepCheck_sound_sub` with an explicit added set, which depends only on `A Q * M P`, `d`, `rest`. -/
theorem chainAdd_sound {Q : Finset ℕ} {qs : List ℕ} (hqs : ∀ q ∈ Q, q ∈ qs) :
    ∀ (rest : List ℕ) (P : Finset ℕ) (d R Em lb : ℕ),
      Admissible P → (∀ a ∈ P, ∀ b ∈ Q, Nat.Coprime a b) → 1 ∉ P →
      Dev P Q = d → 0 < d → R = M Q * (d :: rest).prod → Em ≡ A Q * M P [MOD R] →
      lb ≤ A Q * M P → stepCheck qs R Em lb d rest = true →
      Disjoint P (chainAdd (A Q * M P) d rest) ∧ (chainAdd (A Q * M P) d rest).card = rest.length ∧
      Admissible (P ∪ chainAdd (A Q * M P) d rest) ∧ 1 ∉ P ∪ chainAdd (A Q * M P) d rest ∧
      Dev (P ∪ chainAdd (A Q * M P) d rest) Q = 1 := by
  intro rest
  induction rest with
  | nil =>
    intro P d R Em lb hP hcross h1 hdev _ _ _ _ hchk
    simp only [stepCheck, beq_iff_eq] at hchk
    have hX : chainAdd (A Q * M P) d [] = ∅ := rfl
    rw [hX, Finset.union_empty]
    exact ⟨Finset.disjoint_empty_right _, by simp, hP, h1, by rw [hdev, hchk]; rfl⟩
  | cons d' rest ih =>
    intro P d R Em lb hP hcross h1 hdev hd hR hEm hlb hchk
    simp only [stepCheck, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true,
      Nat.ble_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hi, hii⟩, hd'0⟩, hiii⟩, hiv⟩, hnext⟩ := hchk
    set E := A Q * M P with hE
    set Rn := M Q * (d' :: rest).prod with hRn
    have hRdRn : R = d * Rn := by rw [hR, hRn, List.prod_cons]; ring
    have hRdiv : R / d = Rn := by rw [hRdRn, Nat.mul_div_cancel_left _ hd]
    have hdR : d ∣ R := ⟨Rn, hRdRn⟩
    have hRnR : Rn ∣ R := ⟨d, by rw [hRdRn]; ring⟩
    have hd'R : d' ∣ R := by
      rw [hRdRn, hRn, List.prod_cons]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right d' _) _) _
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
    have hsQ : ∀ q ∈ Q, Nat.Coprime s q := by
      intro q hq
      have hqRn : q ∣ Rn := Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ hq) _
      have h3 := hiii q (hqs q hq)
      have h' : (((Em + d') % R) / d) % q = s % q := Nat.ModEq.of_dvd hqRn hsm
      rw [h'] at h3
      have : Nat.gcd q s = 1 := by rw [Nat.gcd_rec]; exact h3
      exact Nat.Coprime.symm this
    have hs1 : 1 < s := by
      have h2 : 2 * d ≤ E + d' := le_trans hiv (by omega)
      rw [← hs] at h2
      have : 2 ≤ s := Nat.le_of_mul_le_mul_right (by rw [mul_comm] at h2; linarith [h2]) hd
      omega
    obtain ⟨hsP, hP', hcross', h1s, hdev', hE'⟩ :=
      implicit_step hP hcross h1 hdev hs hcop hsQ hs1
    obtain ⟨hdis, hcard, hadm, h1X, hdevX⟩ := ih (insert s P) d' Rn
      ((Em % Rn) * (((Em + d') % R) / d) % Rn)
      (min capLB (lb * ((lb + d') / d))) hP' hcross' h1s hdev'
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
    rw [hE'] at hdis hcard hadm h1X hdevX
    have hX : chainAdd E d (d' :: rest) = insert s (chainAdd (E * s) d' rest) := rfl
    have hsX : s ∉ chainAdd (E * s) d' rest :=
      fun h => Finset.disjoint_left.mp hdis (Finset.mem_insert_self s P) h
    rw [hX, Finset.union_insert, ← Finset.insert_union]
    refine ⟨?_, ?_, hadm, h1X, hdevX⟩
    · rw [Finset.disjoint_insert_right]
      exact ⟨hsP, Finset.disjoint_of_subset_left (Finset.subset_insert s P) hdis⟩
    · rw [Finset.card_insert_of_notMem hsX, hcard]
      rfl

/-- `M P − A P = 1` (and `M P ≥ 3`) ⟹ appending `M P − 1` gives a Giuga sequence of value 1. -/
theorem giuga_of_dev_one {P : Finset ℕ} (hP : Admissible P) (h1 : 1 ∉ P) (hdev : Dev P {1} = 1)
    (hN : 3 ≤ M P) : M P - 1 ∉ P ∧ IsGiuga (insert (M P - 1) P) 1 := by
  obtain ⟨hpos, hpw⟩ := hP
  set N := M P with hNdef
  have hM1 : M ({1} : Finset ℕ) = 1 := by simp [M]
  have hA1 : A ({1} : Finset ℕ) = 1 := by simp [A, M]
  have hMA : (A P : ℚ) = (N : ℚ) - 1 := by
    have h := hdev
    simp only [Dev, hM1, hA1, Nat.cast_one, one_mul] at h
    have : ((N : ℤ) : ℚ) - ((A P : ℤ) : ℚ) = 1 := by exact_mod_cast h
    push_cast at this
    linarith
  have hNq : (3 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  have hn0 : (N : ℚ) ≠ 0 := ne_of_gt (by linarith)
  have hn1 : (N : ℚ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hsumP : (∑ x ∈ P, (x : ℚ)⁻¹) = ((N : ℚ) - 1) / N := by
    rw [sum_inv_eq hpos, hMA]
  have hprodP : (∏ x ∈ P, (x : ℚ)) = N := by simp [hNdef, M]
  have hz1 : 1 < N - 1 := by omega
  have hzq : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hz_notdvd : ¬ (N - 1) ∣ N := by
    intro h
    have h' : (N - 1) ∣ N - (N - 1) := Nat.dvd_sub h (dvd_refl _)
    rw [show N - (N - 1) = 1 by omega] at h'
    have := Nat.le_of_dvd one_pos h'
    omega
  have hzP : N - 1 ∉ P := fun h => hz_notdvd (Finset.dvd_prod_of_mem _ h)
  refine ⟨hzP, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hz1
    · have := hpos x hx
      have hx1 : x ≠ 1 := fun h => h1 (h ▸ hx)
      omega
  · rw [Finset.sum_insert hzP, Finset.prod_insert hzP, hsumP, hprodP, hzq]
    push_cast; field_simp; ring

/-- **Block swap.** Two admissible seeds with the same product and the same deviation, followed by the
same passing chain, give two Giuga sequences of value 1 that share the added set `X` and the appended
element, hence have the same product. -/
theorem swap_pair {P0 P0' : Finset ℕ} {d0 : ℕ} {rest : List ℕ}
    (hA : Admissible P0) (hA' : Admissible P0') (h1 : 1 ∉ P0) (h1' : 1 ∉ P0')
    (hM : M P0 = M P0') (hdev : Dev P0 {1} = d0) (hdev' : Dev P0' {1} = d0) (hd0 : 0 < d0)
    (h3 : 3 ≤ M P0)
    (hchk : stepCheck [1] (M ({1} : Finset ℕ) * (d0 :: rest).prod)
      ((A ({1} : Finset ℕ) * M P0) % (M ({1} : Finset ℕ) * (d0 :: rest).prod))
      (A ({1} : Finset ℕ) * M P0) d0 rest = true) :
    ∃ X : Finset ℕ, X.card = rest.length ∧ Disjoint P0 X ∧ Disjoint P0' X ∧
      Admissible (P0 ∪ X) ∧ Admissible (P0' ∪ X) ∧ M (P0 ∪ X) = M (P0' ∪ X) ∧
      M (P0 ∪ X) - 1 ∉ P0 ∪ X ∧ M (P0 ∪ X) - 1 ∉ P0' ∪ X ∧
      IsGiuga (insert (M (P0 ∪ X) - 1) (P0 ∪ X)) 1 ∧
      IsGiuga (insert (M (P0 ∪ X) - 1) (P0' ∪ X)) 1 := by
  have hcr : ∀ (P : Finset ℕ), ∀ a ∈ P, ∀ b ∈ ({1} : Finset ℕ), Nat.Coprime a b := by
    intro P a _ b hb; rw [Finset.mem_singleton.mp hb]; exact Nat.coprime_one_right a
  have hqs : ∀ q ∈ ({1} : Finset ℕ), q ∈ [1] := by decide
  obtain ⟨hd, hc, hadm, h1X, hdevX⟩ := chainAdd_sound hqs rest P0 d0 _ _ _ hA (hcr P0) h1 hdev hd0
    rfl (Nat.mod_modEq _ _) le_rfl hchk
  have hchk' := hchk
  rw [hM] at hchk'
  obtain ⟨hd', -, hadm', h1X', hdevX'⟩ := chainAdd_sound hqs rest P0' d0 _ _ _ hA' (hcr P0') h1'
    hdev' hd0 rfl (Nat.mod_modEq _ _) le_rfl hchk'
  rw [← hM] at hd' hadm' h1X' hdevX'
  set X := chainAdd (A ({1} : Finset ℕ) * M P0) d0 rest with hXdef
  have hMX : M (P0 ∪ X) = M (P0' ∪ X) := by
    unfold M at hM ⊢
    rw [Finset.prod_union hd, Finset.prod_union hd', hM]
  have hN : 3 ≤ M (P0 ∪ X) := by
    have hdvd : M P0 ∣ M (P0 ∪ X) := by
      unfold M; exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
    exact le_trans h3 (Nat.le_of_dvd (M_pos hadm.1) hdvd)
  obtain ⟨hz, hg⟩ := giuga_of_dev_one hadm h1X hdevX hN
  obtain ⟨hz', hg'⟩ := giuga_of_dev_one hadm' h1X' hdevX' (hMX ▸ hN)
  rw [← hMX] at hz' hg'
  exact ⟨X, hc, hd, hd', hadm, hadm', hMX, hz, hz', hg, hg'⟩

/-- A list with positive, pairwise-coprime entries gives an admissible finset. -/
lemma admissible_of_list (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hpw : l.Pairwise (fun a b => Nat.gcd a b = 1)) : Admissible l.toFinset := by
  refine ⟨fun a ha => hpos a (List.mem_toFinset.mp ha), ?_⟩
  intro a ha b hb hab
  have : Std.Symm (fun a b : ℕ => Nat.gcd a b = 1) := ⟨fun x y h => by simpa [Nat.gcd_comm] using h⟩
  exact hpw.forall (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab

end Erdos307.GiugaFamily
