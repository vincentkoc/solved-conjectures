import CunninghamJonesNearbyRootBijection

/-! Two matched separated roots generate the same simple dyadic field. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField
open scoped Classical
noncomputable section

theorem nearby_root_mem {P : LocalPolynomial} {x y : Dyadic} (hx : x∈P.rootSet Dyadic)
    (away : unitSeparated P) (near : ‖x-y‖<1) : x∈ℚ_[2]⟮y⟯ := by
  apply IsKrasner.krasner (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R:=ℚ_[2]) x)).separable
    (IsAlgClosed.splits _) (Algebra.IsIntegral.isIntegral _)
  intro v conj ne
  obtain ⟨σ,hσ⟩ := isConjRoot_iff_exists_algEquiv.mp conj
  have root : v∈P.rootSet Dyadic := by
    have e : σ.symm x=v := by rw [←hσ,AlgEquiv.symm_apply_apply]
    rw [←e]
    exact Polynomial.rootSet_maps_to' (fun h => h) σ.symm.toAlgHom hx
  exact near.trans_le (away _ hx _ root ne)

theorem stable_splitting_field {P Q : LocalPolynomial} (qm : Q.Monic) (sep : P.Separable)
    (degree : Q.natDegree=P.natDegree) (away : unitSeparated P)
    (small : ∀ x∈P.rootSet Dyadic, ‖(Q.map (algebraMap ℚ_[2] Dyadic)).eval x‖<1) :
    localSplitting P=localSplitting Q := by
  obtain ⟨f,near,apart⟩ := nearby_bijection qm sep degree away small
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    let z : P.rootSet Dyadic := ⟨x,hx⟩
    have sub : ℚ_[2]⟮(f z).val⟯≤localSplitting Q :=
      adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin _ _ (f z).property)
    exact sub (nearby_root_mem hx away (near z))
  · apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    obtain ⟨x,hx⟩ := f.surjective (⟨y,hy⟩ : Q.rootSet Dyadic)
    have d : ‖y-x.val‖<1 := by
      have e : (f x).val=y := congrArg Subtype.val hx
      rw [norm_sub_rev,←e];exact near x
    have sub : ℚ_[2]⟮x.val⟯≤localSplitting P :=
      adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin _ _ x.property)
    exact sub (nearby_root_mem hy apart d)

#print axioms nearby_root_mem
#print axioms stable_splitting_field
end
end CunninghamChain.JonesFactorCounting.TameFields
