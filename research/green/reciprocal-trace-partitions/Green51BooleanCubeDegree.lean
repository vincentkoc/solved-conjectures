import Green51UniformCubeCorrelation
import Green53PolynomialColours

/-! # Mixed differences and binary polynomial colourings -/

open scoped Pointwise

open Finset Green51FibreBalance Green53PolynomialColours
open scoped BigOperators Classical

namespace Green51ReciprocalCubes

variable {K : Type*} [AddCommGroup K] [Fintype K]

theorem translate_product (f : K → ℤ) (s : ℕ) (h : Fin s → K) (x a : K) :
    cubeProduct (fun y => f (y+a)) s h x=cubeProduct f s h (x+a) := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    simp only [cubeProduct,ih,add_right_comm x (h 0) a]

theorem difference_product (f : K → ℤ) (s : ℕ) (h : Fin (s+1) → K) (x : K) :
    cubeProduct f (s+1) h x=cubeProduct (fun y => f y*f (y+h 0)) s (Fin.tail h) x := by
  rw [product_twist,translate_product,cubeProduct]

theorem boolean_flat (d : ℕ) (f : K → ZMod 2) (bounded : Degree d f) (h : Fin (d+1) → K) (x : K) :
    cubeProduct (fun y => sign (f y)) (d+1) h x=1 := by
  induction d generalizing f x with
  | zero =>
    change sign (f x)*sign (f (x+h 0))=1
    rw [bounded x,bounded (x+h 0),←sign_sum,CharTwo.add_self_eq_zero,sign_zero]
  | succ d ih =>
    rw [difference_product]
    have eq : (fun y => sign (f y)*sign (f (y+h 0)))=fun y => sign (fwdDiff (h 0) f y) := by
      funext y
      rw [←sign_sum]
      congr 1
      simp [fwdDiff,CharTwo.sub_eq_add,add_comm]
    rw [eq]
    exact ih _ (bounded (h 0)) _ x

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.translate_product
#print axioms Green51ReciprocalCubes.difference_product
#print axioms Green51ReciprocalCubes.boolean_flat
