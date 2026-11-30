import Green51RestrictedDualObservation
import Green51QueryLikelihoodSupport

/-! # The uniform matrix law induced by anchored ambient query labels -/

open scoped Pointwise

namespace Green51AdaptiveFlatIdentification
open Finset Green53BasisHoles Green51HiddenFlatSampling
open scoped Classical

theorem balanced_preimage {G W : Type*} [AddGroup G] [AddCommGroup W] [Fintype G] [Fintype W] [DecidableEq W]
    (f : G →+ W) (onto : Function.Surjective f) (T : Finset W) :
    (univ.filter (fun x : G => f x∈T)).card*Fintype.card W=T.card*Fintype.card G := by
  let m := (univ.filter (fun x : G => f x=0)).card
  have same (y : W) : (univ.filter (fun x : G => f x=y)).card=m :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (onto y) (onto 0)
  have fibre (B : Finset W) : (univ.filter (fun x : G => f x∈B)).card=B.card*m := by
    have a := sum_card_fiberwise_eq_card_filter (univ : Finset G) B f
    simpa [same,nsmul_eq_mul] using a.symm
  have all : Fintype.card G=Fintype.card W*m := by simpa using fibre (univ : Finset W)
  rw [fibre T,all]
  ring

def translate_tuple {d h : ℕ} (w : Cube d) : (Fin h → Cube d) ≃ (Fin h → Cube d) :=
  Equiv.piCongrRight fun _ => Equiv.subRight w

attribute [local instance] matrixFintype
theorem count_matrix_event {d : ℕ} (h : ℕ) (D : Finset (Cube d)) (w : Cube d)
    (T : Finset (normalSpace D w →ₗ[Bit] Cube h)) :
    (univ.filter (fun a : Fin h → Cube d => evaluations h D w (fun j => a j-w)∈T)).card*
      Fintype.card (normalSpace D w →ₗ[Bit] Cube h)=T.card*Fintype.card (Fin h → Cube d) := by
  let f := (evaluations h D w).toAddMonoidHom
  have eq : (univ.filter (fun a : Fin h → Cube d => evaluations h D w (fun j => a j-w)∈T)).card=
      (univ.filter (fun a => f a∈T)).card := by
    rw [card_filter,card_filter]
    exact Fintype.sum_equiv (translate_tuple w) _ _ (fun _ => rfl)
  rw [eq]
  exact balanced_preimage f (evaluations_onto h D w) T

end Green51AdaptiveFlatIdentification

#print axioms Green51AdaptiveFlatIdentification.balanced_preimage
#print axioms Green51AdaptiveFlatIdentification.count_matrix_event
