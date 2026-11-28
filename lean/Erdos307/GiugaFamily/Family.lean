import Erdos307.GiugaFamily.Basic

/-!
# Many seeds, one chain (V7, 2026-11-28)

`swap_one`: any admissible seed `P` with the same product and the same value-1 deviation as a reference seed
`P0` whose chain passes `stepCheck` receives the *same* added set `X = chainAdd (A {1} * M P0) d0 rest`, and
`insert (M (P ∪ X) − 1) (P ∪ X)` is a Giuga sequence of value 1. Applied to a list of seeds this gives a family of
Giuga sequences with a common product (`family_of_seeds`).
-/

namespace Erdos307.GiugaFamily

open Erdos307 Finset

theorem swap_one {P0 P : Finset ℕ} {d0 : ℕ} {rest : List ℕ}
    (hA : Admissible P) (h1 : 1 ∉ P) (hM : M P = M P0) (hdev : Dev P {1} = d0) (hd0 : 0 < d0)
    (h3 : 3 ≤ M P0)
    (hchk : stepCheck [1] (M ({1} : Finset ℕ) * (d0 :: rest).prod)
      ((A ({1} : Finset ℕ) * M P0) % (M ({1} : Finset ℕ) * (d0 :: rest).prod))
      (A ({1} : Finset ℕ) * M P0) d0 rest = true) :
    Disjoint P (chainAdd (A ({1} : Finset ℕ) * M P0) d0 rest) ∧
    (chainAdd (A ({1} : Finset ℕ) * M P0) d0 rest).card = rest.length ∧
    Admissible (P ∪ chainAdd (A ({1} : Finset ℕ) * M P0) d0 rest) ∧
    M (P ∪ chainAdd (A ({1} : Finset ℕ) * M P0) d0 rest) =
      M P0 * M (chainAdd (A ({1} : Finset ℕ) * M P0) d0 rest) ∧
    M (P ∪ chainAdd (A ({1} : Finset ℕ) * M P0) d0 rest) - 1 ∉
      P ∪ chainAdd (A ({1} : Finset ℕ) * M P0) d0 rest ∧
    IsGiuga (insert (M (P ∪ chainAdd (A ({1} : Finset ℕ) * M P0) d0 rest) - 1)
      (P ∪ chainAdd (A ({1} : Finset ℕ) * M P0) d0 rest)) 1 := by
  have hcr : ∀ a ∈ P, ∀ b ∈ ({1} : Finset ℕ), Nat.Coprime a b := by
    intro a _ b hb; rw [Finset.mem_singleton.mp hb]; exact Nat.coprime_one_right a
  have hqs : ∀ q ∈ ({1} : Finset ℕ), q ∈ [1] := by decide
  have hchk' := hchk
  rw [← hM] at hchk'
  obtain ⟨hd, hc, hadm, h1X, hdevX⟩ := chainAdd_sound hqs rest P d0 _ _ _ hA hcr h1 hdev hd0
    rfl (Nat.mod_modEq _ _) le_rfl hchk'
  rw [hM] at hd hc hadm h1X hdevX
  have hMX : M (P ∪ chainAdd (A ({1} : Finset ℕ) * M P0) d0 rest) =
      M P0 * M (chainAdd (A ({1} : Finset ℕ) * M P0) d0 rest) := by
    have hu : M (P ∪ chainAdd (A ({1} : Finset ℕ) * M P0) d0 rest) =
        M P * M (chainAdd (A ({1} : Finset ℕ) * M P0) d0 rest) := Finset.prod_union hd
    rw [hu, hM]
  have hN : 3 ≤ M (P ∪ chainAdd (A ({1} : Finset ℕ) * M P0) d0 rest) := by
    have hdvd : M P ∣ M (P ∪ chainAdd (A ({1} : Finset ℕ) * M P0) d0 rest) := by
      unfold M; exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
    exact le_trans (hM ▸ h3) (Nat.le_of_dvd (M_pos hadm.1) hdvd)
  obtain ⟨hz, hg⟩ := giuga_of_dev_one hadm h1X hdevX hN
  exact ⟨hd, hc, hadm, hMX, hz, hg⟩

/-- Distinctness from a witness pair: if `x ∈ U`, `y ∈ V`, `x ≠ y`, `gcd x y ≠ 1`, and `V` is admissible, then
`x ∉ V`. -/
lemma not_mem_of_witness {V : Finset ℕ} {x y : ℕ} (hV : Admissible V) (hy : y ∈ V) (hxy : x ≠ y)
    (hg : Nat.gcd x y ≠ 1) : x ∉ V := fun hx => hg (hV.2 hx hy hxy)

/-- **Family theorem.** A list-indexed family of seeds `seed n` (`n < k`), all admissible with the same product
and deviation as `seed 0`, one passing chain for `seed 0`, and for every `n ≠ m` a witness pair
`x ∈ seed n`, `y ∈ seed m` with `x ≠ y`, `gcd x y ≠ 1`, gives `k` pairwise distinct Giuga sequences of value 1
with a common product, each of size `|seed n| + rest.length + 1`. -/
theorem family_of_seeds (seed : ℕ → List ℕ) (k d0 : ℕ) (rest : List ℕ)
    (hpos : ∀ n < k, ∀ x ∈ seed n, 0 < x)
    (hpw : ∀ n < k, (seed n).Pairwise (fun a b => Nat.gcd a b = 1))
    (h1 : ∀ n < k, 1 ∉ seed n)
    (hM : ∀ n < k, M (seed n).toFinset = M (seed 0).toFinset)
    (hdev : ∀ n < k, Dev (seed n).toFinset {1} = d0) (hd0 : 0 < d0)
    (h3 : 3 ≤ M (seed 0).toFinset)
    (hchk : stepCheck [1] (M ({1} : Finset ℕ) * (d0 :: rest).prod)
      ((A ({1} : Finset ℕ) * M (seed 0).toFinset) % (M ({1} : Finset ℕ) * (d0 :: rest).prod))
      (A ({1} : Finset ℕ) * M (seed 0).toFinset) d0 rest = true)
    (hwit : ∀ n < k, ∀ m < k, n ≠ m → ∃ x ∈ seed n, ∃ y ∈ seed m, x ≠ y ∧ Nat.gcd x y ≠ 1) :
    ∃ T : ℕ → Finset ℕ, (∀ n < k, ∀ m < k, n ≠ m → T n ≠ T m) ∧ (∀ n < k, IsGiuga (T n) 1) ∧
      (∀ n < k, ((T n : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime) ∧
      (∀ n < k, ∏ x ∈ T n, x = ∏ x ∈ T 0, x) ∧
      (∀ n < k, (T n).card = (seed n).toFinset.card + rest.length + 1) := by
  set X := chainAdd (A ({1} : Finset ℕ) * M (seed 0).toFinset) d0 rest with hX
  have key : ∀ n < k, Disjoint (seed n).toFinset X ∧ X.card = rest.length ∧
      Admissible ((seed n).toFinset ∪ X) ∧ M ((seed n).toFinset ∪ X) = M (seed 0).toFinset * M X ∧
      M ((seed n).toFinset ∪ X) - 1 ∉ (seed n).toFinset ∪ X ∧
      IsGiuga (insert (M ((seed n).toFinset ∪ X) - 1) ((seed n).toFinset ∪ X)) 1 := fun n hn =>
    swap_one (admissible_of_list _ (hpos n hn) (hpw n hn)) (by simpa using h1 n hn) (hM n hn)
      (hdev n hn) hd0 h3 hchk
  set z := M (seed 0).toFinset * M X - 1 with hz
  refine ⟨fun n => insert z ((seed n).toFinset ∪ X), ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn m hm hnm heq
    obtain ⟨x, hx, y, hy, hxy, hg⟩ := hwit n hn m hm hnm
    obtain ⟨-, -, -, hMn, hzn, -⟩ := key n hn
    obtain ⟨-, -, hadm, hMm, hzm, -⟩ := key m hm
    have hxn : x ∈ (seed n).toFinset ∪ X := Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
    have hxz : x ≠ z := by rintro rfl; rw [hMn] at hzn; exact hzn hxn
    have heq' : insert z ((seed n).toFinset ∪ X) = insert z ((seed m).toFinset ∪ X) := heq
    have hxT : x ∈ insert z ((seed m).toFinset ∪ X) := heq' ▸ Finset.mem_insert_of_mem hxn
    rcases Finset.mem_insert.mp hxT with h | h
    · exact hxz h
    · exact not_mem_of_witness hadm (Finset.mem_union_left _ (List.mem_toFinset.mpr hy)) hxy hg h
  · intro n hn
    obtain ⟨-, -, -, hMn, -, hg⟩ := key n hn
    rw [hMn] at hg; exact hg
  · intro n hn
    obtain ⟨-, -, hadm, hMn, -, -⟩ := key n hn
    have hpos : 0 < M ((seed n).toFinset ∪ X) := M_pos hadm.1
    have hcop : Nat.Coprime z (M ((seed n).toFinset ∪ X)) := by
      rw [hz, ← hMn]
      have e : M ((seed n).toFinset ∪ X) = (M ((seed n).toFinset ∪ X) - 1) + 1 := by omega
      conv => rhs; rw [e]
      simp
    show ((insert z ((seed n).toFinset ∪ X) : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime
    rw [Finset.coe_insert]
    refine hadm.2.insert fun x hx _ => ?_
    have hxz : Nat.Coprime z x := hcop.coprime_dvd_right (Finset.dvd_prod_of_mem _ hx)
    exact ⟨hxz, hxz.symm⟩
  · intro n hn
    obtain ⟨-, -, -, hMn, hzn, -⟩ := key n hn
    obtain ⟨-, -, -, hM0, hz0, -⟩ := key 0 (by omega)
    rw [hMn] at hzn; rw [hM0] at hz0
    rw [Finset.prod_insert hzn, Finset.prod_insert hz0]
    have : ∏ x ∈ (seed n).toFinset ∪ X, x = ∏ x ∈ (seed 0).toFinset ∪ X, x := by
      have h1' := hMn; have h2' := hM0; unfold M at h1' h2'; rw [h1', h2']
    rw [this]
  · intro n hn
    obtain ⟨hd, hc, -, hMn, hzn, -⟩ := key n hn
    rw [hMn] at hzn
    rw [Finset.card_insert_of_notMem hzn, Finset.card_union_of_disjoint hd, hc]

end Erdos307.GiugaFamily
