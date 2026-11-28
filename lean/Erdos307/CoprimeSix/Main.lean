import Erdos307.CoprimeSix.Cert

/-!
# V2 headline statements: Znám solution and Giuga sequence with every term coprime to 6

Stated in the vocabulary of `ZnamOdd.odd_znam_solution` and `GiugaOdd.odd_giuga_sequence` /
`Erdos307.IsGiuga`, with `Odd x` strengthened to `Nat.Coprime x 6`.
-/

namespace Erdos307.CoprimeSix

open Erdos307

/-- **A Znám solution coprime to 6**: 368 distinct integers > 1, none divisible by 2 or 3, each a proper
divisor of the product of the others plus 1; equivalently `∑ 1/x + 1/∏ x = 1`. -/
theorem znam_solution_coprime_six :
    ∃ S : Finset ℕ, S.card = 368 ∧ (∀ x ∈ S, Nat.Coprime x 6 ∧ 1 < x) ∧
      (∀ x ∈ S, x ∣ (∏ y ∈ S.erase x, y) + 1 ∧ x ≠ (∏ y ∈ S.erase x, y) + 1) ∧
      (∑ x ∈ S, (x : ℚ)⁻¹) + (∏ x ∈ S, (x : ℚ))⁻¹ = 1 := by
  obtain ⟨S, hadm, h1, h6, hdev, -, hcard⟩ := Cert.chain_set
  obtain ⟨hgt, hz, hrec⟩ := znam_package hadm h1 hdev fun x hx => odd_of_coprime_six (h6 x hx)
  exact ⟨S, hcard, fun x hx => ⟨h6 x hx, hgt x hx⟩, hz, hrec⟩

/-- **A Giuga sequence coprime to 6**: 370 distinct integers > 1, none divisible by 2 or 3, with
`∑ 1/x − 1/∏ x = 1`. -/
theorem giuga_sequence_coprime_six :
    ∃ T : Finset ℕ, T.card = 370 ∧ (∀ x ∈ T, Nat.Coprime x 6) ∧ IsGiuga T 1 := by
  obtain ⟨S, hadm, h1, h6, hdev, hmod, hcard⟩ := Cert.chain_set
  obtain ⟨hgt, -, hrec⟩ := znam_package hadm h1 hdev fun x hx => odd_of_coprime_six (h6 x hx)
  obtain ⟨haS, hbS, hab, hG, ha6, hb6⟩ := giuga_ext_two hgt hrec hmod
  refine ⟨_, ?_, ?_, hG⟩
  · have haS' : (∏ x ∈ S, x) + 2 ∉ insert ((∏ x ∈ S, x) + ((∏ x ∈ S, x) ^ 2 - 1) / 2) S := by
      intro h; rcases Finset.mem_insert.mp h with h | h
      · exact hab h
      · exact haS h
    rw [Finset.card_insert_of_notMem haS', Finset.card_insert_of_notMem hbS, hcard]
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha6
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb6
    · exact h6 x hx

end Erdos307.CoprimeSix
