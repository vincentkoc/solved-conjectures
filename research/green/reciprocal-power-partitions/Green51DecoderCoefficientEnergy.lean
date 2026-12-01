import Green51BooleanFibreCharacters
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Parseval and Cauchy bounds for arbitrary Boolean decoders -/

open scoped Pointwise

open Finset Green51FibreBalance Green51ReciprocalCubes
open scoped Classical BigOperators

namespace Green51ReciprocalPowers

variable {X V : Type*} [Fintype X] [AddCommGroup V] [Module F V] [Fintype V] [Fintype (Module.Dual F V)]

noncomputable def characterTotal (f : X → V) (w : X → ℤ) (l : Module.Dual F V) : ℤ :=
  ∑ x : X,w x*sign (l (f x))

theorem fibre_energy (f : X → V) (w : X → ℤ) :
    (Fintype.card (Module.Dual F V):ℤ)*(∑ v : V,(cellSum f w v)^2) =
      ∑ l : Module.Dual F V,(characterTotal f w l)^2 := by
  classical
  rw [mul_sum]
  calc _ = ∑ v : V,∑ l : Module.Dual F V,(sign (l v)*cellSum f w v)*characterTotal f w l := by
             apply sum_congr rfl
             intro v _
             rw [pow_two,←mul_assoc,fibre_projection,sum_mul]
             apply sum_congr rfl
             intro l _
             unfold characterTotal
             ring
       _ = _ := by
             rw [sum_comm]
             apply sum_congr rfl
             intro l _
             rw [←sum_mul,←decoder_sum f w (fun v => sign (l v)),pow_two]
             rfl

theorem decoder_square (f : X → V) (w : X → ℤ) (g : V → F)
    (size : Fintype.card V=Fintype.card (Module.Dual F V)) :
    (∑ x : X,w x*sign (g (f x)))^2 ≤ ∑ l : Module.Dual F V,(characterTotal f w l)^2 := by
  classical
  rw [decoder_sum f w (fun v => sign (g v))]
  apply (sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun v => sign (g v)*cellSum f w v)).trans
  have unit (y : F) : sign y^2=1 := by decide +revert
  simp only [mul_pow,unit,one_mul,card_univ,size]
  exact (fibre_energy f w).le

end Green51ReciprocalPowers

#print axioms Green51ReciprocalPowers.fibre_energy
#print axioms Green51ReciprocalPowers.decoder_square
