import Green51SystematicChecks
import Green51AffineRankTest

/-! # A full-rank sixteen-label zero sum without an affine three-space -/

open Finset Green50Downsets Green50Sharp Green51TenDimensions Green51SystematicChecks
open scoped Pointwise symmDiff
namespace Green51FullRankRelation
local notation "V" => Cube 12

private def units : List ℕ := [0,1,2,4,8,16,32,64,128,256,512,1024,2048]
private def extra : List ℕ := [127,911,3087]

/-- The zero label, twelve independent binary unit columns, and three check columns. -/
def labels : Finset V := rows 12 units ∪ rows 12 extra

theorem labels_card : labels.card = 16 := by decide +kernel

private theorem free (T : Finset V) (sub : T⊆labels) (sz : T.card=4 ∨ T.card=6) :
    (∑ x∈T,x) ≠ 0 :=
  no_short_sum 12 units extra (by decide +kernel) (by decide +kernel) T sub sz

theorem full_rank : Module.finrank (ZMod 2) (Green51PairedTypes.directions labels)=12 := by
  have units : ∀i:Fin 12,Pi.single i (1:ZMod 2)∈labels := by decide +kernel
  have zero : (0:V)∈labels := by decide +kernel
  have u (i:Fin 12) : Pi.single i (1:ZMod 2)∈Green51PairedTypes.directions labels := by
    apply Submodule.subset_span
    change Pi.single i (1:ZMod 2)∈labels+labels
    simpa only [add_zero] using add_mem_add (units i) zero
  have all:Green51PairedTypes.directions labels=⊤ := by
    apply top_unique
    rw [←(Pi.basisFun (ZMod 2) (Fin 12)).span_eq]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;rw [Pi.basisFun_apply];exact u i)
  rw [all,finrank_top]
  simp [Cube]

theorem full_rank_counterexample :
    labels.card=16 ∧ (∑a∈labels,a)=0 ∧ ¬∃p,FlatAt labels p := by
  refine ⟨labels_card,by decide +kernel,?_⟩
  rw [Green51AffineRankTest.affine_iff labels (by rw [labels_card];decide)]
  rintro (⟨T,sub,sz,zero⟩|⟨T,sub,sz,_,rank⟩)
  · exact free T sub sz zero
  · have eq:T=labels := eq_of_subset_of_card_le sub (by rw [sz,labels_card])
    rw [eq,full_rank] at rank
    omega

end Green51FullRankRelation
#print axioms Green51FullRankRelation.full_rank
#print axioms Green51FullRankRelation.full_rank_counterexample
