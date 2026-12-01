import Green51OddCubicOrbitCancellation

/-! # realizing any linear test on powers with one extra common-leading graph -/

open scoped Pointwise

open Green51FibreBalance Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51TwistedGraphs
open scoped Classical

namespace Green51PowerSubspaceCovers

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I]

noncomputable def anchored (C : K →ₗ[F] (I → F)) : Option I → K
  | none => 0
  | some i => coefficient C (LinearMap.proj i)

theorem vertical_value (t : K) (i : Option I) :
    rightMap (fun _ : Option I => (1:K)) 0 0 t i=Algebra.trace F K t := by
  change Algebra.trace F K ((t+0*0+0*0^2)/1)=_
  simp

theorem anchor_value (C : K →ₗ[F] (I → F)) (x : K) :
    reciprocalMap (fun _ => 1) (anchored C) x none=0 := by
  change Algebra.trace F K ((0/1)*x)=0
  simp

theorem chosen_value (C : K →ₗ[F] (I → F)) (x : K) (i : I) :
    reciprocalMap (fun _ => 1) (anchored C) x (some i)=C x i := by
  change Algebra.trace F K ((coefficient C (LinearMap.proj i)/1)*x)=_
  rw [div_one,←coefficient_eval]
  rfl

theorem every_kernel (C : K →ₗ[F] (I → F)) :
    cancellationSpace (reciprocalMap (fun _ => 1) (anchored C)) (rightMap (fun _ : Option I => (1:K)) 0 0)=C.ker := by
  ext x
  constructor
  · rintro ⟨t,ht⟩
    have at_zero := congrFun ht none
    rw [vertical_value,anchor_value] at at_zero
    change C x=0
    funext i
    have at_i := congrFun ht (some i)
    rw [vertical_value,chosen_value,at_zero] at at_i
    exact at_i.symm
  · intro hx
    refine ⟨0,?_⟩
    funext i
    cases i with
    | none => rw [vertical_value,anchor_value,map_zero]
    | some i =>
      rw [vertical_value,chosen_value,map_zero,show C x=0 from hx]
      rfl

end Green51PowerSubspaceCovers

#print axioms Green51PowerSubspaceCovers.vertical_value
#print axioms Green51PowerSubspaceCovers.anchor_value
#print axioms Green51PowerSubspaceCovers.chosen_value
#print axioms Green51PowerSubspaceCovers.every_kernel
