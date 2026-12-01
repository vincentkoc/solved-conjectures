import Green51RandomFrobeniusMatrices

/-! # restriction of a random matrix to an input subspace and output quotient -/

open scoped Pointwise

open Green51FibreBalance
open scoped Classical

namespace Green51RandomFrobeniusShears

variable {K W : Type*} [AddCommGroup K] [Module F K] [AddCommGroup W] [Module F W]

noncomputable def restriction (S : Submodule F K) (V : Submodule F W) :
    (K →ₗ[F] W) →+ (S →ₗ[F] (W ⧸ V)) where
  toFun A := V.mkQ.comp (A.comp S.subtype)
  map_zero' := by ext; simp
  map_add' A B := by ext; simp

theorem restriction_onto (S : Submodule F K) (V : Submodule F W) : Function.Surjective (restriction S V) := by
  obtain ⟨L,hl⟩ := S.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  obtain ⟨R,hr⟩ := V.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr V.mkQ_surjective)
  intro A
  refine ⟨R.comp (A.comp L),?_⟩
  ext x
  change V.mkQ (R (A (L (S.subtype x))))=A x
  have left : L (S.subtype x)=x := DFunLike.congr_fun hl x
  rw [left]
  exact DFunLike.congr_fun hr (A x)

end Green51RandomFrobeniusShears

#print axioms Green51RandomFrobeniusShears.restriction_onto
