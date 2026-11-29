import Green51AttainingRootRows

/-! # Counting all larger supports containing a fixed graph seed -/

open scoped Pointwise

namespace Green51SparseRootExamples
open Finset Green51OneHoleRoots Green51ExceptionalRoots
open scoped Classical Pointwise
variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

theorem support_count (A : Finset W) (f : W→Tri) (good : CompleteOn A f) (t : ℕ) (hs : 1 < A.card+t) :
    (Fintype.card W-A.card).choose t ≤ (attainingRows (W×Tri) (A.card+t)).card := by
  classical
  let F := (univ \ A).powersetCard t
  have count : F.card=(Fintype.card W-A.card).choose t := by simp [F,card_sdiff_of_subset]
  rw [←count]
  let B (T : Finset W) := originRow W fourSites+partialGraph (A∪T) f
  have dis {T : Finset W} (ht : T∈F) : Disjoint A T := by
    obtain ⟨inc,_⟩ := mem_powersetCard.mp ht
    exact disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (inc hy)).2 hx)
  apply card_le_card_of_injOn B
  · intro T ht
    have hj : (A∪T).card=A.card+t := by rw [card_union_of_disjoint (dis ht),(mem_powersetCard.mp ht).2]
    have ok := four_attaining (A∪T) f (hj ▸ hs) (complete_mono (subset_union_left) good)
      four_hole.1 four_hole.2.1 (by decide : ((1,1,1):Tri)≠0) four_hole.2.2
    change B T ∈ attainingRows (W×Tri) (A.card+t)
    simpa only [B,hj] using ok
  · intro T ht U hu eq
    have h := congrArg (fun R : Finset (W×Tri) => R.image Prod.fst) eq
    change (B T).image Prod.fst=(B U).image Prod.fst at h
    simp only [B,projected_row _ _ _ four_hole.2.1] at h
    ext x
    by_cases hx : x∈A
    · have l := disjoint_left.mp (dis ht) hx
      have r := disjoint_left.mp (dis hu) hx
      simp only [l,r]
    · simpa only [mem_union,hx,false_or] using Finset.ext_iff.mp h x

theorem support_count_at (A : Finset W) (f : W→Tri) (good : CompleteOn A f) {d : ℕ}
    (enough : A.card ≤ d) (big : 1 < d) :
    (Fintype.card W-A.card).choose (d-A.card) ≤ (attainingRows (W×Tri) d).card := by
  have eq : A.card+(d-A.card)=d := by omega
  simpa only [eq] using support_count A f good (d-A.card) (by omega)

end Green51SparseRootExamples

#print axioms Green51SparseRootExamples.support_count
#print axioms Green51SparseRootExamples.support_count_at
