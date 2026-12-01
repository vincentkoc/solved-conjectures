import Green91ShiftedCoinMargins
import Green91ResidualReadTwo

/-! # Flips and restrictions of the fair edge cube -/

open Finset Green91AdaptiveQueryCylinder Green91ResidualReadTwo Green91ShiftedCoinMargins
open Green91UniformTranscriptTail
open scoped symmDiff Classical

namespace Green91SignedStarCube

variable {X : Type*} [DecidableEq X]

theorem flip (R W : Finset X) (hW : W ⊆ R) (f : Finset X → ℝ) :
    cube R ∅ (fun A => f (A ∆ W)) = cube R ∅ f := by
  classical
  simp only [cube,union_empty]
  congr 1
  have hmem (A : Finset X) (hA : A ∈ R.powerset) : A ∆ W ∈ R.powerset :=
    mem_powerset.2 (Finset.symmDiff_subset_union.trans (union_subset (mem_powerset.1 hA) hW))
  apply Finset.sum_bij' (fun A _ => A ∆ W) (fun A _ => A ∆ W)
  · exact hmem
  · exact hmem
  · intro A _; simp
  · intro A _; simp
  · intro A _; rfl

theorem restrict_union (R K : Finset X) (hK : Disjoint K R) (f : Finset X → ℝ) :
    cube (K ∪ R) ∅ (fun A => f (A ∩ R)) = cube R ∅ f := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    simp only [empty_union,cube,union_empty]
    congr 1
    apply Finset.sum_congr rfl
    intro A hA
    rw [Finset.inter_eq_left.2 (mem_powerset.1 hA)]
  | @insert x K hx ih =>
    obtain ⟨hr,hkr⟩ := Finset.disjoint_insert_left.1 hK
    have h := ih hkr
    rw [Finset.insert_union,←half_avg,Green39WeightedSubsetAverage.avg_insert _ _
      (show x ∉ K ∪ R by simp [hx,hr])]
    simp_rw [Finset.insert_inter_of_notMem hr]
    simp_rw [← add_mul,show (1/2:ℝ)+1/2=1 by norm_num,one_mul,half_avg]
    exact h

theorem signed_star (U R W : Finset X) (hR : R ⊆ U) (hW : W ⊆ R) (d : ℕ) :
    cube U ∅ (fun A => flag (R.card < d+2*((A ∩ R) ∆ W).card)) ≤
      1/2+d*Real.sqrt (2/(R.card+1 : ℝ)) := by
  have h := restrict_union R (U \ R) (Finset.disjoint_left.2 fun _ h => (Finset.mem_sdiff.1 h).2)
    (fun A => flag (R.card < d+2*(A ∆ W).card))
  rw [Finset.sdiff_union_of_subset hR] at h
  rw [h,flip _ _ hW (fun A => flag (R.card < d+2*A.card))]
  exact shifted_tail R d

#print axioms signed_star
end Green91SignedStarCube
