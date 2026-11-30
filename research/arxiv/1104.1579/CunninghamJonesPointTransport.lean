import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.FieldTheory.PolynomialGaloisGroup

/-! A transitive root action is doubly transitive if one point stabilizer is transitive on the other roots. -/
namespace CunninghamChain.JonesRootAction
open MulAction Polynomial Polynomial.Gal
noncomputable section

theorem double_transitive_of_anchor {G V : Type*} [Group G] [MulAction G V] [IsPretransitive G V]
    (a : V) (fix : ∀ x y : V, x≠a → y≠a → ∃ g : G, g • a=a ∧ g • x=y) :
    IsMultiplyPretransitive G V 2 := by
  rw [is_two_pretransitive_iff]
  intro b c d e bc de
  obtain ⟨u,hu⟩ := exists_smul_eq (M:=G) b a
  obtain ⟨v,hv⟩ := exists_smul_eq (M:=G) d a
  have x : u • c≠a := hu ▸ (MulAction.injective u).ne bc.symm
  have y : v • e≠a := hv ▸ (MulAction.injective v).ne de.symm
  obtain ⟨s,sa,sc⟩ := fix _ _ x y
  refine ⟨v⁻¹*(s*u),?_,?_⟩
  · rw [mul_smul,mul_smul,hu,sa,←hv,inv_smul_smul]
  · rw [mul_smul,mul_smul,sc,inv_smul_smul]

theorem splitting_field_pairs {F : Type*} [Field F] (p : F[X]) (E : Type*) [Field E] [Algebra F E]
    [Fact ((p.map (algebraMap F E)).Splits)]
    (double : IsMultiplyPretransitive p.Gal (p.rootSet E) 2) :
    IsMultiplyPretransitive p.Gal (p.rootSet p.SplittingField) 2 := by
  apply is_two_pretransitive_iff.mpr
  intro x y a b xy ab
  let f := rootsEquivRoots p E
  obtain ⟨g,gx,gy⟩ := is_two_pretransitive_iff.mp double (f.injective.ne xy) (f.injective.ne ab)
  refine ⟨g,f.injective ?_,f.injective ?_⟩
  · simpa only [Gal.smul_def,f,Equiv.symm_apply_apply] using gx
  · simpa only [Gal.smul_def,f,Equiv.symm_apply_apply] using gy

#print axioms double_transitive_of_anchor
#print axioms splitting_field_pairs
end
end CunninghamChain.JonesRootAction
