import Mathlib

/-! # Counting simultaneous coordinate agreements from factorial moments -/

open scoped Pointwise

open Finset
namespace Green53BasisHoles

variable {X I : Type*} [DecidableEq I]

theorem sample_incidence (F : Finset X) (N : Finset I) (M : X → Finset I)
    (sub : ∀ x ∈ F, M x ⊆ N) (t : ℕ) :
    ∑ x ∈ F, (M x).card.choose t =
      ∑ T ∈ N.powersetCard t, (F.filter fun x => T ⊆ M x).card := by
  classical
  calc
    _ = ∑ x ∈ F, ∑ T ∈ N.powersetCard t, if T ⊆ M x then 1 else 0 := by
      apply sum_congr rfl
      intro x hx
      have eqn : ((N.powersetCard t).filter fun T => T ⊆ M x) = (M x).powersetCard t := by
        ext T
        simp only [mem_filter,mem_powersetCard]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (sub x hx),h.2⟩,h.1⟩⟩
      simpa [← sum_filter,eqn]
    _ = _ := by rw [sum_comm]; simp [← sum_filter]

theorem agreement_count (F : Finset X) (N : Finset I) (M : X → Finset I)
    (sub : ∀ x ∈ F, M x ⊆ N) (s t : ℕ)
    (samples : ∀ T ∈ N.powersetCard t, (F.filter fun x => T ⊆ M x).card * 2^t ≤ F.card) :
    (F.filter fun x => s ≤ (M x).card).card * s.choose t * 2^t ≤ F.card * N.card.choose t := by
  classical
  have lower : (F.filter fun x => s ≤ (M x).card).card * s.choose t ≤
      ∑ x ∈ F, (M x).card.choose t := by
    calc
      _ = ∑ x ∈ F, if s ≤ (M x).card then s.choose t else 0 := by simp [← sum_filter]
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        split_ifs with h
        · exact Nat.choose_le_choose t h
        · exact Nat.zero_le _
  calc
    _ ≤ (∑ x ∈ F, (M x).card.choose t) * 2^t := Nat.mul_le_mul_right _ lower
    _ = ∑ T ∈ N.powersetCard t, (F.filter fun x => T ⊆ M x).card * 2^t := by
      rw [sample_incidence F N M sub, sum_mul]
    _ ≤ ∑ _T ∈ N.powersetCard t, F.card := sum_le_sum samples
    _ = _ := by simp [Nat.mul_comm]

end Green53BasisHoles

#print axioms Green53BasisHoles.sample_incidence
#print axioms Green53BasisHoles.agreement_count
