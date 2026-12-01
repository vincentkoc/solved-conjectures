import Erdos722CayleyCircleResidual

/-! An injective parametrization by all the scalars of a finite line
exhausts the line. Its affine centroid therefore vanishes for q>2. -/
namespace Erdos722.QuadraticCircleRigidity
open Finset
variable {L : Type*} [Field L] (F : Subfield L) [Fintype F]

theorem zero_of_line_samples (large : 2<Fintype.card F) (h : F → L) (inj : Function.Injective h)
    (d e : L) (line : ∀ x : F,∃ y : F,h x=d+(y:L)*e) : ∑ x : F,h x=0 := by
  classical
  choose j hj using line
  have ji : Function.Injective j := fun x y eq ↦ inj ((hj x).trans ((congrArg (fun v : F ↦ d+(v:L)*e) eq).trans (hj y).symm))
  let p := Equiv.ofBijective j (Finite.injective_iff_bijective.mp ji)
  calc
    ∑ x : F,h x = ∑ x : F,(d+(p x:L)*e) := sum_congr rfl fun x _ ↦ hj x
    _ = _ := (Equiv.sum_comp p (fun x : F ↦ d+(x:L)*e)).trans (affine_sum F large d e)

end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.zero_of_line_samples
