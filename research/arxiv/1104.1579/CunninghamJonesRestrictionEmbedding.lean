import Mathlib

/-! Realize iterated polynomial Galois restrictions using one compatible pair of field embeddings. -/
namespace CunninghamChain.JonesJointFields
open Polynomial
open scoped Classical
noncomputable section

theorem restriction_embedding {F L : Type*} [Field F] [Field L] [Algebra F L]
    {p r : F[X]} (dv : p∣r) (nz : r≠0) [Fact ((r.map (algebraMap F L)).Splits)] (σ : Gal(L/F)) :
    ∃ j : p.SplittingField →ₐ[F] L, ∀ x, j ((Gal.restrictDvd dv (Gal.restrict r L σ)) x)=σ (j x) := by
  let E := r.SplittingField
  let : Fact ((p.map (algebraMap F E)).Splits) :=
    ⟨(SplittingField.splits r).of_dvd (map_ne_zero nz) ((map_dvd_map' _).mpr dv)⟩
  let i := IsScalarTower.toAlgHom F p.SplittingField E
  let h := IsScalarTower.toAlgHom F E L
  let τ := Gal.restrict r L σ
  have first (x : p.SplittingField) : i ((Gal.restrictDvd dv τ) x)=τ (i x) := by
    rw [Gal.restrictDvd_def,dif_neg nz]
    exact AlgEquiv.restrictNormal_commutes τ p.SplittingField x
  refine ⟨h.comp i,fun x => ?_⟩
  exact (congrArg h (first x)).trans (AlgEquiv.restrictNormal_commutes σ E (i x))

#print axioms restriction_embedding
end
end CunninghamChain.JonesJointFields
