import Green51TraceCubeProducts

/-! # Cauchy–Schwarz for products on finite additive cubes -/

open scoped Pointwise

open Finset
open scoped BigOperators Classical

namespace Green51ReciprocalCubes

variable {K : Type*} [AddCommGroup K] [Fintype K]

noncomputable def mass (f : K → ℤ) (s : ℕ) : ℤ :=
  ∑ h : Fin s → K,∑ x : K,cubeProduct f s h x

theorem sum_translates (f : K → ℤ) :
    (∑ a : K, ∑ x : K,f x*f (x+a))=(∑ x : K,f x)^2 := by
  classical
  rw [sum_comm]
  calc _ = ∑ x : K,f x*(∑ y : K,f y) := by
             apply sum_congr rfl
             intro x _
             rw [←mul_sum]
             exact congrArg (fun z => f x*z) (Equiv.sum_comp (Equiv.addLeft x) f)
       _ = _ := by rw [←sum_mul,pow_two]

theorem cube_mean_squares (f : K → ℤ) (s : ℕ) :
    mass f (s+1)=∑ h : Fin s → K,(∑ x : K,cubeProduct f s h x)^2 := by
  classical
  unfold mass
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s+1) => K))
    (fun h => ∑ x : K,cubeProduct f (s+1) h x),Fintype.sum_prod_type,sum_comm]
  change (∑ h : Fin s → K,∑ a : K,∑ x : K,cubeProduct f (s+1) (Fin.cons a h) x)=_
  apply sum_congr rfl
  intro h _
  simp only [cubeProduct,Fin.tail_cons,Fin.cons_zero]
  exact sum_translates _

theorem cube_cauchy (f : K → ℤ) (s : ℕ) :
    (mass f s)^2 ≤ (Fintype.card K:ℤ)^s*mass f (s+1) := by
  rw [cube_mean_squares]
  unfold mass
  simpa [Fintype.card_fun] using
    (sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin s → K)))
      (f := fun h => ∑ x : K,cubeProduct f s h x))

theorem mass_zero (f : K → ℤ) : mass f 0=∑ x : K,f x := by simp [mass,cubeProduct]

theorem nonnegative_successor (f : K → ℤ) (s : ℕ) : 0 ≤ mass f (s+1) := by
  rw [cube_mean_squares]
  exact sum_nonneg (fun _ _ => sq_nonneg _)

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.sum_translates
#print axioms Green51ReciprocalCubes.cube_mean_squares
#print axioms Green51ReciprocalCubes.cube_cauchy
#print axioms Green51ReciprocalCubes.mass_zero
#print axioms Green51ReciprocalCubes.nonnegative_successor
