import Green51InverseSubspaceRecurrence

/-! # Translation and scaling of binary reciprocal sums -/

open scoped Pointwise

open Finset
open scoped Classical

namespace Green51ReciprocalCubes

variable {K : Type*} [Field K] [CharP K 2]

theorem cube_translate (f : K → K) (s : ℕ) (h : Fin s → K) (x a : K)
    (ha : subspaceMap s h a=0) : cubeSum f s h (x+a)=cubeSum f s h x := by
  induction s generalizing x a with
  | zero =>
    change a=0 at ha
    simp [ha]
  | succ s ih =>
    change subspaceMap s (Fin.tail h) a*(subspaceMap s (Fin.tail h) a+
      subspaceMap s (Fin.tail h) (h 0))=0 at ha
    rcases mul_eq_zero.mp ha with left|right
    · simp only [cubeSum]
      rw [ih _ x a left,show x+a+h 0=x+h 0+a by abel,ih _ (x+h 0) a left]
    · have eq : subspaceMap s (Fin.tail h) (a+h 0)=0 := by rwa [map_additive]
      have twice : x+h 0+(a+h 0)=x+a := by
        rw [show x+h 0+(a+h 0)=(x+a)+(h 0+h 0) by abel,CharTwo.add_self_eq_zero,add_zero]
      have u := ih (Fin.tail h) (x+h 0) (a+h 0) eq
      have v := ih (Fin.tail h) x (a+h 0) eq
      simp only [cubeSum]
      rw [twice] at u
      rw [u,add_assoc,v,add_comm]

theorem dependent_cube (f : K → K) (s : ℕ) (h : Fin s → K) (x : K)
    (dep : numerator s h=0) : cubeSum f s h x=0 := by
  induction s generalizing x with
  | zero => exact (one_ne_zero dep).elim
  | succ s ih =>
    change numerator s (Fin.tail h)*subspaceMap s (Fin.tail h) (h 0)=0 at dep
    rcases mul_eq_zero.mp dep with dep|dep
    · simp only [cubeSum,ih _ _ dep,add_zero]
    · rw [cubeSum,cube_translate f s (Fin.tail h) x (h 0) dep,CharTwo.add_self_eq_zero]

theorem inverse_scaling (s : ℕ) (h : Fin s → K) (x a : K) :
    cubeSum (fun y : K => y⁻¹) s (fun i => a*h i) (a*x)=
      a⁻¹*cubeSum (fun y : K => y⁻¹) s h x := by
  induction s generalizing x with
  | zero => simp [cubeSum,mul_comm]
  | succ s ih =>
    simp only [cubeSum]
    rw [←mul_add]
    change cubeSum _ s (fun i => a*Fin.tail h i) (a*x)+
      cubeSum _ s (fun i => a*Fin.tail h i) (a*(x+h 0))=_
    rw [ih,ih,mul_add]

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.cube_translate
#print axioms Green51ReciprocalCubes.dependent_cube
#print axioms Green51ReciprocalCubes.inverse_scaling
