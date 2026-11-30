import Erdos478ReciprocalParameterDegree

/-! Integer independence for a sequence whose entries successively leave their preceding fields. -/
namespace Erdos478.ProjectiveErasures
open Finset
noncomputable section

theorem independent_over_preceding_subfields {K : Type*} [Field K] [CharZero K] {s : ℕ}
    (w : Fin s → K) (E : Fin s → Subfield K) (prior : ∀ i j,i<j → w i∈E j)
    (fresh : ∀ j,w j∉E j) (u : Fin s → ℤ) (non : u≠0) :
    ∑ i,(u i : K)*w i ≠ 0 := by
  classical
  let A := univ.filter fun j => u j ≠ 0
  obtain ⟨j,jn⟩ : ∃ j,u j≠0 := by simpa [funext_iff] using non
  have hA : A.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,jn⟩⟩
  let l := A.max' hA
  have last : u l≠0 := (mem_filter.mp (max'_mem A hA)).2
  let S := ∑ i ∈ univ.erase l,(u i : K)*w i
  have inside : S∈E l := by
    apply (E l).sum_mem
    intro i hi
    by_cases z : u i=0
    · simp [z]
    · have le : i≤l := le_max' _ _ (mem_filter.mpr ⟨mem_univ i,z⟩)
      exact (E l).mul_mem ((E l).intCast_mem _) (prior _ _ (lt_of_le_of_ne le (mem_erase.mp hi).1))
  intro rel
  have eq : S+(u l : K)*w l=0 := by
    rw [←rel]
    exact sum_erase_add _ _ (mem_univ l)
  have nz : (u l : K)≠0 := Int.cast_ne_zero.mpr last
  have value : w l = -S/(u l : K) := by
    apply (eq_div_iff nz).mpr
    linear_combination eq
  exact fresh l (value ▸ (E l).div_mem ((E l).neg_mem inside) ((E l).intCast_mem _))

#print axioms independent_over_preceding_subfields
end
end Erdos478.ProjectiveErasures
