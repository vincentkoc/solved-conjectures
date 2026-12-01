import Green51BinaryColumnRecurrence
import Green51UniformMatrixImageOrbit

/-! # the exact nonzero image-avoidance probability of a uniform binary matrix -/

open scoped Pointwise

open Finset Green51FibreBalance Module
open scoped Classical

namespace Green51CubicMatrixProfile

variable {U W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
  [Fintype U] [Fintype W] [Fintype (U →ₗ[F] W)]

theorem basis_image (L : U →ₗ[F] W) :
    L.range=Submodule.span F (Set.range (fun i => L (Module.finBasis F U i))) := by
  have eq := Submodule.map_span L (Set.range (Module.finBasis F U))
  rw [(Module.finBasis F U).span_eq,Submodule.map_top,←Set.range_comp] at eq
  exact eq

theorem uniform_image (y : W) (ny : y≠0) :
    ((univ.filter (fun L : U →ₗ[F] W => y∉L.range)).card:ℝ)/Fintype.card (U →ₗ[F] W) =
      missed (finrank F U) (finrank F W) := by
  let b := Module.finBasis F U
  let d := finrank F U
  let e := (b.constr (M' := W) F).toEquiv
  have im (a : Fin d → W) : (e a).range=Submodule.span F (Set.range a) := by
    rw [basis_image]
    congr 2
    funext i
    exact b.constr_basis F a i
  have count : (univ.filter (fun L : U →ₗ[F] W => y∉L.range)).card =
      (univ.filter (fun a : Fin d → W => y∉Submodule.span F (Set.range a))).card := by
    rw [card_filter,card_filter,←e.sum_comp]
    apply sum_congr rfl
    intro a _
    rw [im]
  have card : Fintype.card (U →ₗ[F] W)=(Fintype.card W)^d :=
    (Fintype.card_congr e.symm).trans (by simp [Fintype.card_fun,d])
  rw [count,card,Nat.cast_pow]
  exact column_law d W y ny

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.basis_image
#print axioms Green51CubicMatrixProfile.uniform_image
