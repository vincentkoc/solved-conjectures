import CunninghamJonesTameRadicalFields

/-! In a fixed algebraic closure, equal simple root fields have
equal splitting fields for their minimal polynomials. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField
open scoped Classical
noncomputable section

def localSplitting (P : ℚ_[2][X]) : IntermediateField ℚ_[2] Dyadic :=
  IntermediateField.adjoin ℚ_[2] (P.rootSet Dyadic)

theorem hull_le {x y : Dyadic} (mem : x∈ℚ_[2]⟮y⟯) :
    localSplitting (minpoly ℚ_[2] x) ≤ localSplitting (minpoly ℚ_[2] y) := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro z hz
  have cx := (isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral (R:=ℚ_[2]) x)).mpr hz
  obtain ⟨σ,hσ⟩ := isConjRoot_iff_exists_algEquiv.mp cx.symm
  have im : σ x∈(ℚ_[2]⟮y⟯).map σ.toAlgHom := ⟨x,mem,rfl⟩
  rw [IntermediateField.adjoin_map,Set.image_singleton] at im
  have iy : σ y∈(minpoly ℚ_[2] y).rootSet Dyadic :=
    (isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral (R:=ℚ_[2]) y)).mp (isConjRoot_of_algEquiv y σ)
  have sub : ℚ_[2]⟮σ y⟯ ≤ localSplitting (minpoly ℚ_[2] y) :=
    adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin _ _ iy)
  exact hσ ▸ sub im

theorem equal_hulls {x y : Dyadic} (eq : ℚ_[2]⟮x⟯=ℚ_[2]⟮y⟯) :
    localSplitting (minpoly ℚ_[2] x)=localSplitting (minpoly ℚ_[2] y) :=
  le_antisymm (hull_le (eq ▸ mem_adjoin_simple_self _ x)) (hull_le (eq.symm ▸ mem_adjoin_simple_self _ y))

theorem linear_hull (c : ℚ_[2]) {Q : ℚ_[2][X]} (qm : Q.Monic) :
    localSplitting ((X-C c)*Q)=localSplitting Q := by
  have mon := (monic_X_sub_C c).mul qm
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z h
    have eq := mon.mem_rootSet.mp h
    simp only [map_mul,map_sub,aeval_X,aeval_C,mul_eq_zero,sub_eq_zero] at eq
    rcases eq with eq | eq
    · exact eq ▸ (localSplitting Q).algebraMap_mem c
    · exact IntermediateField.subset_adjoin _ _ (qm.mem_rootSet.mpr eq)
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z h
    apply IntermediateField.subset_adjoin _ _
    exact mon.mem_rootSet.mpr (by simp only [map_mul,qm.mem_rootSet.mp h,mul_zero])

#print axioms equal_hulls
#print axioms linear_hull
end
end CunninghamChain.JonesFactorCounting.TameFields
