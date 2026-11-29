import Green53CovectorTransport
import Green53ProductTrialCounts
import Green53BasisRelationRows

/-! # A nonempty mixed coordinate relation under independent uniform bases -/

open scoped Pointwise

open Finset
namespace Green53BasisHoles
open scoped Classical

theorem relation_trial_bound {K n : ℕ} (T : Finset (Fin K × Fin n)) (live : T.Nonempty) :
    (univ.filter fun b : Fin K → Frame n => ∑ z ∈ T, readings b z = 0).card * (2^n-1) ≤
      Fintype.card (Fin K → Frame n) := by
  classical
  obtain ⟨⟨i,j⟩,hit⟩ := live
  apply slice_bound i _ (2^n-1)
  intro z
  let e := Equiv.funSplitAt i (Frame n)
  let base := e.symm (.refl _ _,z)
  let R := ∑ l ∈ univ.erase i, (row_mask T l).comp (base l).toLinearMap
  have other (v : Frame n) (l : Fin K) (ne : l≠i) : e.symm (v,z) l = base l := by
    simp [e,base,Equiv.funSplitAt,Equiv.piSplitAt,ne]
  have row (v : Frame n) :
      ∑ p ∈ T, readings (e.symm (v,z)) p = R + (row_mask T i).comp v.toLinearMap := by
    rw [relation_rows,←sum_erase_add _ _ (mem_univ i)]
    have same := sum_congr (s₁:=univ.erase i) (s₂:=univ.erase i) rfl
      (fun l hl => congrArg (fun b : Frame n => (row_mask T l).comp b.toLinearMap) (other v l (mem_erase.mp hl).1))
    rw [same]
    simp [e,R,Equiv.funSplitAt,Equiv.piSplitAt]
  have eqn : (univ.filter fun v : Frame n => ∑ p ∈ T, readings (e.symm (v,z)) p = 0) =
      univ.filter fun v : Frame n => (row_mask T i).comp v.toLinearMap = -R := by
    apply filter_congr
    intro v _
    rw [row,eq_neg_iff_add_eq_zero,add_comm]
  change (univ.filter fun v : Frame n => ∑ p ∈ T, readings (e.symm (v,z)) p = 0).card * _ ≤ _
  rw [eqn]
  exact covector_orbit_bound _ _ (row_mask_nonzero T hit)

end Green53BasisHoles

#print axioms Green53BasisHoles.relation_trial_bound
