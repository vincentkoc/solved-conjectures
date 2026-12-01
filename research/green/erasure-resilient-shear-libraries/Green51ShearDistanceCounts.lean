import Green51ShearDistanceMoments

/-! # Testing all nonzero binary messages for resilient shear corrections -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51BalancedOmissions
open scoped Classical BigOperators

namespace Green51ShearErasureCodes

noncomputable def formFintype (s : ℕ) : Fintype (Module.Dual F (Fin s → F)) :=
  Fintype.ofInjective (fun φ : Module.Dual F (Fin s → F) => (φ : (Fin s → F) → F)) DFunLike.coe_injective

noncomputable def forms (s : ℕ) : Finset (Module.Dual F (Fin s → F)) := by
  classical
  letI := formFintype s
  exact univ.erase 0

theorem forms_mem {s : ℕ} (φ : Module.Dual F (Fin s → F)) : φ∈forms s ↔ φ≠0 := by
  classical
  simp [forms]

theorem forms_size (s : ℕ) : (forms s).card=2^s-1 := by
  classical
  letI := formFintype s
  rw [forms,card_erase_of_mem (mem_univ _),card_univ,Module.card_eq_pow_finrank (K:=F),
    Subspace.dual_finrank_eq,Module.finrank_fin_fun,ZMod.card]

noncomputable def smallCount {s t : ℕ} (M : Fin t → Fin s → F) (d : ℕ) : ℕ :=
  ((forms s).filter fun φ => (support M φ).card≤d).card

theorem smallCount_cast {s t : ℕ} (M : Fin t → Fin s → F) (d : ℕ) :
    (smallCount M d:ℝ)=countLow (forms s) d M := by
  classical
  simp only [smallCount,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,countLow,low]
  apply sum_congr rfl
  intro φ _
  by_cases h : (support M φ).card≤d <;> simp [h]

theorem zero_count {s t : ℕ} (M : Fin t → Fin s → F) (d : ℕ) :
    smallCount M d=0 ↔ codeDistanceAbove M d := by
  classical
  simp only [smallCount,card_eq_zero,eq_empty_iff_forall_notMem,mem_filter,forms_mem,
    not_and,not_le,codeDistanceAbove]

end Green51ShearErasureCodes

#print axioms Green51ShearErasureCodes.formFintype
#print axioms Green51ShearErasureCodes.forms
#print axioms Green51ShearErasureCodes.forms_mem
#print axioms Green51ShearErasureCodes.forms_size
#print axioms Green51ShearErasureCodes.smallCount
#print axioms Green51ShearErasureCodes.smallCount_cast
#print axioms Green51ShearErasureCodes.zero_count
