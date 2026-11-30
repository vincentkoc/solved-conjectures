import CunninghamJonesPointTransport
import Mathlib.FieldTheory.SplittingField.Construction

/-! A single linear root and an irreducible complementary factor over an extension
field force double transitivity for a globally irreducible polynomial. -/
namespace CunninghamChain.JonesRootAction
open Polynomial Polynomial.Gal MulAction
noncomputable section

theorem double_transitive_of_local_factor {F D : Type*} [Field F] [Field D] [Algebra F D]
    {p : F[X]} (irr : Irreducible p) (a : D) {Q : D[X]} (qi : Irreducible Q)
    (localEq : p.map (algebraMap F D)=(X-C a)*Q) :
    IsMultiplyPretransitive p.Gal (p.rootSet p.SplittingField) 2 := by
  let E := Q.SplittingField
  have over : p.map (algebraMap F E)=(X-C (algebraMap D E a))*Q.map (algebraMap D E) := by
    rw [IsScalarTower.algebraMap_eq F D E,←map_map,localEq,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C]
  let : Fact ((p.map (algebraMap F E)).Splits) :=
    ⟨over ▸ (Splits.X_sub_C _).mul (SplittingField.splits Q)⟩
  let : IsPretransitive p.Gal (p.rootSet E) := galAction_isPretransitive p E irr
  have root (x : E) : x∈p.rootSet E ↔ (x-algebraMap D E a)*Q.aeval x=0 := by
    rw [mem_rootSet,←eval_map_algebraMap,over,eval_mul,eval_sub,eval_X,eval_C,eval_map_algebraMap]
    simp [irr.ne_zero]
  let z : p.rootSet E := ⟨algebraMap D E a,(root _).mpr (by simp)⟩
  apply splitting_field_pairs p E
  apply double_transitive_of_anchor z
  intro x y hx hy
  have hit (t : p.rootSet E) (ne : t≠z) : Q.aeval t.val=0 := by
    have h := mul_eq_zero.mp ((root t.val).mp t.property)
    exact h.resolve_left (sub_ne_zero.mpr (fun eq => ne (Subtype.ext eq)))
  have mm := (minpoly.eq_of_irreducible qi (hit y hy)).symm.trans (minpoly.eq_of_irreducible qi (hit x hx))
  obtain ⟨σ,hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit E).mp mm
  let τ := σ.restrictScalars F
  refine ⟨Gal.restrict p E τ,Subtype.ext ?_,Subtype.ext ?_⟩
  · rw [Gal.restrict_smul]
    exact σ.commutes a
  · rw [Gal.restrict_smul]
    exact hσ

#print axioms double_transitive_of_local_factor
end
end CunninghamChain.JonesRootAction
