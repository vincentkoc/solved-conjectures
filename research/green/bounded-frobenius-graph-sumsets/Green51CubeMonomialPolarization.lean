import Green51PolarProducts

/-! # Polarization of monomials written as products of Frobenius powers -/

open scoped Pointwise

open Finset Fintype Green51ReciprocalCubes
open scoped Classical BigOperators

namespace Green51ReducedTrace

variable {K J : Type*} [Field K] [CharP K 2] [Fintype J] [DecidableEq J]

noncomputable def powerMap (K : Type*) [Field K] [CharP K 2] (j : ℕ) : K →+ K :=
  (iterateFrobenius K 2 j).toAddMonoidHom

theorem power_factors (b : J → ℕ) (x : K) :
    x^(∑ j,2^(b j)) = ∏ j,powerMap K (b j) x := by
  simp [powerMap,iterateFrobenius_def,prod_pow_eq_pow_sum]

theorem short_power (b : J → ℕ) {s : ℕ} (small : Fintype.card J < s) (h : Fin s → K) (x : K) :
    cubeSum (fun y => y^(∑ j,2^(b j))) s h x = 0 := by
  simp_rw [power_factors]
  exact short_product _ small h x

theorem full_power (b : J → ℕ) {s : ℕ} (same : Fintype.card J = s) (h : Fin s → K) (x : K) :
    cubeSum (fun y => y^(∑ j,2^(b j))) s h x = ∑ e : J ≃ Fin s,∏ j,(h (e j))^(2^(b j)) := by
  simp_rw [power_factors]
  simpa [powerMap,iterateFrobenius_def] using full_product (fun j => powerMap K (b j)) same h x

theorem cube_scaled (c : K) (f : K → K) (s : ℕ) (h : Fin s → K) (x : K) :
    cubeSum (fun y => c*f y) s h x = c*cubeSum f s h x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => simp only [cubeSum,ih,mul_add]

theorem cube_sum_family {I : Type*} (T : Finset I) (f : I → K → K) (s : ℕ) (h : Fin s → K) (x : K) :
    cubeSum (fun y => ∑ i∈T,f i y) s h x = ∑ i∈T,cubeSum (f i) s h x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => simp only [cubeSum,ih,sum_add_distrib]

end Green51ReducedTrace

#print axioms Green51ReducedTrace.power_factors
#print axioms Green51ReducedTrace.short_power
#print axioms Green51ReducedTrace.full_power
#print axioms Green51ReducedTrace.cube_scaled
#print axioms Green51ReducedTrace.cube_sum_family
