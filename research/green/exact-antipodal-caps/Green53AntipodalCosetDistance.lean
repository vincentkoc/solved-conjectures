import Green53SingleBallPairBudget
import Green53ParityThresholds

/-! # A point near the antipode in any affine subspace -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53ExactMedianCaps
open scoped Classical

theorem coset_zero_budget {n : ℕ} (g : Frame n) (S : AffineSubspace (ZMod 2) (Cube n))
    (nonempty : (S : Set (Cube n)).Nonempty) :
    ∃ x∈S,(zeros (g x)).card+Module.finrank (ZMod 2) S.direction≤n := by
  classical
  obtain ⟨p,hp⟩ := nonempty
  let Q := S.direction.mkQ.comp g.symm.toLinearMap
  obtain ⟨T,_,size,correct⟩ := Green53ParityThreshold.sparse_correction Q univ
  obtain ⟨u,sparse,matchQ⟩ := correct (g p-1) (by simp)
  let x := g.symm (1+u)
  have eqn : Q (1+u)=Q (g p) := by
    rw [map_add,matchQ,map_sub]
    abel
  have same : S.direction.mkQ x=S.direction.mkQ p := by
    change S.direction.mkQ x=S.direction.mkQ (g.symm (g p)) at eqn
    simpa using eqn
  have diff : x-p∈S.direction := by
    rw [←Submodule.ker_mkQ S.direction,LinearMap.mem_ker,map_sub,same,sub_self]
  have inside : x∈S := (AffineSubspace.vsub_right_mem_direction_iff_mem hp x).mp diff
  have cover : zeros (g x) ⊆ T := by
    intro j hj
    by_contra h
    have h0 := (mem_filter.mp hj).2
    change g (g.symm (1+u)) j=0 at h0
    simpa [sparse j h] using h0
  have dim := S.direction.finrank_quotient_add_finrank
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at dim
  exact ⟨x,inside,(Nat.add_le_add_right ((card_le_card cover).trans size) _).trans_eq dim⟩

end Green53ExactMedianCaps

#print axioms Green53ExactMedianCaps.coset_zero_budget
