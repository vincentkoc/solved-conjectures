import Green51TracePairOrthogonality

/-! # Signed fibre counts and binary character projections -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped BigOperators Classical

namespace Green51ReciprocalCubes

variable {X V : Type*} [Fintype X] [AddCommGroup V] [Module F V] [Fintype V]

noncomputable def cellSum (f : X → V) (w : X → ℤ) (v : V) : ℤ :=
  ∑ x : X,if f x=v then w x else 0

theorem fibre_projection [Fintype (Module.Dual F V)] (f : X → V) (w : X → ℤ) (v : V) :
    (Fintype.card (Module.Dual F V):ℤ)*cellSum f w v =
      ∑ l : Module.Dual F V,sign (l v)*(∑ x : X,w x*sign (l (f x))) := by
  classical
  unfold cellSum
  rw [mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset (Module.Dual F V)))]
  apply sum_congr rfl
  intro x _
  have delta := dual_delta (f x-v)
  simp only [map_sub,CharTwo.sub_eq_add,sign_sum,sub_eq_zero] at delta
  calc _ = w x*(if f x=v then (Fintype.card (Module.Dual F V):ℤ) else 0) := by
             split <;> ring
       _ = _ := by
             rw [←delta,mul_sum]
             apply sum_congr rfl
             intro l _
             ring

theorem decoder_sum (f : X → V) (w : X → ℤ) (g : V → ℤ) :
    (∑ x : X,w x*g (f x))=∑ v : V,g v*cellSum f w v := by
  classical
  unfold cellSum
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset V))]
  apply sum_congr rfl
  intro x _
  simp [mul_ite,mul_comm]

theorem sign_abs (a : F) : |(sign a:ℝ)|=1 := by
  by_cases eq : a=0 <;> simp [sign,eq]

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.fibre_projection
#print axioms Green51ReciprocalCubes.decoder_sum
#print axioms Green51ReciprocalCubes.sign_abs
