import Green51MovingFrobeniusPatternError
import Green51LinearModelImage

/-! # the linear support for a family of physical cubic graph rows -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs Green51QuarticGraphs
open scoped Classical

namespace Green51FrobeniusCubicOrbit

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

noncomputable def modelMap (u b : I → K) : K×K →ₗ[F] (I → F) :=
  (reciprocalMap u b).coprod (rightMap u 0 0)

theorem model_eval (u b : I → K) (p : K×K) : modelMap u b p=joint id (reciprocalMap u b) (rightMap u 0 0) p := rfl

theorem off_image (u b z : I → K) (nu : ∀ i,u i≠0) (e : ℕ) (w : I → F)
    (off : w-parityVector K I∉(modelMap u b).range) :
    frequency (fun i => polynomial (u i) (b i) (z i) (e+2)) w=0 := by
  classical
  have actual : membershipWord (fun i => polynomial (u i) (b i) (z i) (e+2)) =
      fun p : K×K => hitWord u z (shears b (e+2)) p.1 p.2 := by
    funext p
    simpa only [polynomial_eq] using word_eq u z (shears b (e+2)) p.1 p.2
  rw [frequency,actual,changed_count u z (shears b (e+2)) nu,signal_eq]
  have none : kept (joint (·^degree e) (reciprocalMap u b) (rightMap u 0 0)) (w-parityVector K I)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p mem
    exact off ⟨(p.1^degree e,p.2),(mem_kept _ _ _).mp mem |>.2⟩
  simp [none]

end Green51FrobeniusCubicOrbit

#print axioms Green51FrobeniusCubicOrbit.model_eval
#print axioms Green51FrobeniusCubicOrbit.off_image
