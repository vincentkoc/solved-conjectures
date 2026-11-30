import Green26RowKernelGeometry

/-! # A support matching and its extra edges -/

open Finset Green26TernaryDifferenceWeights Green26RowKernelGeometry Green26SubspaceMassGap
open scoped Classical

namespace Green26TernarySupportMatching

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Matches (L : Frame ι) (σ : Equiv.Perm ι) : Prop := ∀ i, entry L i (σ i) ≠ 0

def Monomial (L : Frame ι) : Prop :=
  ∃ σ : Equiv.Perm ι, Matches L σ ∧ ∀ i j, i ≠ j → entry L i (σ j) = 0

theorem exists_matching (L : Frame ι) : ∃ σ, Matches L σ := by
  let A := LinearMap.toMatrix' L.toLinearMap
  have hA : A.det ≠ 0 := by
    rw [show A.det = LinearMap.det L.toLinearMap from LinearMap.det_toMatrix' _]
    exact L.isUnit_det'.ne_zero
  rw [Matrix.det_apply'] at hA
  obtain ⟨σ,_,hterm⟩ := exists_ne_zero_of_sum_ne_zero hA
  have hprod : ∏ i, A (σ i) i ≠ 0 := fun h => hterm (by rw [h,mul_zero])
  have hentries := prod_ne_zero_iff.mp hprod
  refine ⟨σ.symm,fun i => ?_⟩
  simpa [A,entry,LinearMap.toMatrix'_apply] using hentries (σ.symm i) (mem_univ _)

theorem extra {L : Frame ι} {σ : Equiv.Perm ι} (hσ : Matches L σ) (h : ¬ Monomial L) :
    ∃ i j, i ≠ j ∧ entry L i (σ j) ≠ 0 := by
  by_contra! hall
  exact h ⟨σ,hσ,hall⟩

theorem crossing {L : Frame ι} {σ : Equiv.Perm ι} (hσ : Matches L σ) {i j : ι}
    (he : entry L i (σ j) ≠ 0) {T : Finset ι} (hi : i ∈ T) (hj : j ∉ T) :
    ¬ Coordinate (kernel L T) := by
  intro hc
  have hsub : insert (σ j) (T.image σ) ⊆ support L T := by
    intro c h
    rcases mem_insert.mp h with rfl | h
    · exact mem_filter.mpr ⟨mem_univ _,i,hi,he⟩
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,k,hk,hσ k⟩
  have hcard := (card_le_card hsub).trans (coordinate_support L T hc)
  have hnot : σ j ∉ T.image σ := by simpa using hj
  rw [card_insert_of_notMem hnot,card_image_of_injective _ σ.injective] at hcard
  omega

end Green26TernarySupportMatching

#print axioms Green26TernarySupportMatching.exists_matching
#print axioms Green26TernarySupportMatching.extra
#print axioms Green26TernarySupportMatching.crossing
