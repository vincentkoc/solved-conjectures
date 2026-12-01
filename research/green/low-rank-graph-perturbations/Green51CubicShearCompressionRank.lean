import Green51CompressedLabelBounds
import Green51LinearObservationMixing

/-! # The image size of a scalar projection of a bilinear observation -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51TwistedGraphs
open scoped Classical BigOperators

namespace Green51CompressedCubicRows

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
variable {V : Type*} [AddCommGroup V] [Module F V]

noncomputable def scalarMap (H : K →ₗ[F] (K →ₗ[F] V)) (l : Module.Dual F V) : K →ₗ[F] K :=
  ((Algebra.traceForm F K).toDual (traceForm_nondegenerate F K)).symm.toLinearMap.comp (H.compr₂ l)

theorem scalar_eval (H : K →ₗ[F] (K →ₗ[F] V)) (l : Module.Dual F V) (x y : K) :
    l (H x y)=Algebra.trace F K (scalarMap H l x*y) := coefficient_eval (H x) l y

theorem image_power {U W : Type*} [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup W] [Module F W] (A : U →ₗ[F] W) :
    (univ.image A).card=2^(Module.finrank F A.range) := by
  classical
  let _ : Finite A.range := Finite.of_surjective A.rangeRestrict (by
    intro v
    obtain ⟨x,hx⟩ := v.property
    exact ⟨x,Subtype.ext hx⟩)
  let _ : Fintype A.range := Fintype.ofFinite _
  have eq : univ.image A=univ.image (fun x : A.range => (x:W)) := by
    ext y
    constructor
    · intro h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨A.rangeRestrict x,mem_univ _,rfl⟩
    · intro h
      obtain ⟨v,_,rfl⟩ := mem_image.mp h
      obtain ⟨x,hx⟩ := v.property
      exact mem_image.mpr ⟨x,mem_univ _,hx⟩
  rw [eq,card_image_of_injective _ Subtype.val_injective,card_univ,Module.card_eq_pow_finrank (K := F),ZMod.card]

theorem factor_label_bound {U : Type*} [AddCommGroup U] [Module F U]
    (A : K →ₗ[F] U) (B : U →ₗ[F] (K →ₗ[F] V)) (l : Module.Dual F V) :
    (labelSet (scalarMap (B.comp A) l)).card ≤ 2^(Module.finrank F A.range) := by
  classical
  let f (z : U) : K := Green51TwistedGraphs.coefficient (B z) l
  have contained : labelSet (scalarMap (B.comp A) l) ⊆ (univ.image A).image f := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨A x,mem_image_of_mem _ (mem_univ x),rfl⟩
  exact (card_le_card contained).trans (card_image_le.trans_eq (image_power A))

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.scalar_eval
#print axioms Green51CompressedCubicRows.image_power
#print axioms Green51CompressedCubicRows.factor_label_bound
