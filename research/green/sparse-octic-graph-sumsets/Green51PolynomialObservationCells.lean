import Green51PolynomialReciprocalMixing
import Green51PolynomialFibreCancellation

/-! # Fourier formulas for joint polynomial and reciprocal observations -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51QuarticGraphs Green51ReciprocalCubes
open scoped Classical Topology BigOperators

namespace Green51TwistedGraphs

variable {X V : Type*} [Fintype X] [AddCommGroup V] [Module F V] [Fintype V]
variable [Fintype (Module.Dual F V)]

noncomputable def mass (f : X → V) (v : V) : ℝ :=
  ((univ.filter (fun x => f x=v)).card:ℝ)/(Fintype.card X:ℝ)

theorem cell_projection (f : X → V) (v : V) :
    mass f v=(∑ l : Module.Dual F V,(sign (l v):ℝ)*
      (((∑ x : X,sign (l (f x)):ℤ):ℝ)/(Fintype.card X:ℝ)))/(Fintype.card (Module.Dual F V):ℝ) := by
  have eq := scaled_projection f (fun _ => (1:ℤ)) v
  simpa [mass,cellSum,sum_boole] using eq

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem diagonal_projection (P A : K → V) (a : Module.Dual F V → K)
    (tr : ∀ l x,l (A x)=Algebra.trace F K (a l*x)) (v : V) :
    mass (fun x => P x+A x⁻¹) v=(∑ l : Module.Dual F V,(sign (l v):ℝ)*
      diagonal (a l) (fun x => l (P x)))/(Fintype.card (Module.Dual F V):ℝ) := by
  have one (l : Module.Dual F V) (x y : K) :
      sign (l (P x+A y))=additive (a l*y)*sign (l (P x)) := by
    rw [map_add,sign_sum,tr,mul_comm]
    rfl
  rw [cell_projection]
  simp only [one,diagonal]

theorem independent_projection (P A : K → V) (a : Module.Dual F V → K)
    (tr : ∀ l x,l (A x)=Algebra.trace F K (a l*x)) (v : V) :
    mass (fun xy : K×K => P xy.1+A xy.2) v=(∑ l : Module.Dual F V,(sign (l v):ℝ)*
      independent (a l) (fun x => l (P x)))/(Fintype.card (Module.Dual F V):ℝ) := by
  have one (l : Module.Dual F V) (x y : K) :
      sign (l (P x+A y))=additive (a l*y)*sign (l (P x)) := by
    rw [map_add,sign_sum,tr,mul_comm]
    rfl
  rw [cell_projection]
  simp only [one,independent,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,pow_two]

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.cell_projection
#print axioms Green51TwistedGraphs.diagonal_projection
#print axioms Green51TwistedGraphs.independent_projection
