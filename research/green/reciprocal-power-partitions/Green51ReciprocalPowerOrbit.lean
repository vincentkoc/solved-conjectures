import Green51ReciprocalDirectionLoss
import Green51CubeMonomialPolarization
import Green51BinaryCubeMeanSquares

/-! # Scaling and positivity for moments of reciprocal monomials -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51ReciprocalCubes
open scoped Classical BigOperators

namespace Green51ReciprocalPowers

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def powerMoment (j s : ℕ) (c : K) : ℤ :=
  ∑ h : Fin s → K, ∑ x : K, additive (c*cubeSum (fun y : K => y⁻¹^j) s h x)

theorem rescale (j s : ℕ) (h : Fin s → K) (x a : K) :
    cubeSum (fun y : K => y⁻¹^j) s (fun i => a*h i) (a*x) =
      a⁻¹^j*cubeSum (fun y : K => y⁻¹^j) s h x := by
  induction s generalizing x with
  | zero => simp [cubeSum,mul_pow,mul_comm]
  | succ s ih =>
    simp only [cubeSum]
    rw [←mul_add]
    change cubeSum _ s (fun i => a*Fin.tail h i) (a*x)+
      cubeSum _ s (fun i => a*Fin.tail h i) (a*(x+h 0))=_
    rw [ih,ih,mul_add]

theorem moment_scale (j s : ℕ) (c u : K) (hu : u≠0) :
    powerMoment j s (c*u^j) = powerMoment j s c := by
  classical
  let e : K ≃ K := Equiv.mulLeft₀ u hu
  let coords : (Fin s → K) ≃ (Fin s → K) := Equiv.arrowCongr (Equiv.refl _) e
  unfold powerMoment
  rw [←coords.sum_comp (fun h => ∑ x : K,additive ((c*u^j)*cubeSum (fun y : K => y⁻¹^j) s h x))]
  apply sum_congr rfl
  intro h _
  rw [←e.sum_comp (fun x => additive ((c*u^j)*cubeSum (fun y : K => y⁻¹^j) s (coords h) x))]
  apply sum_congr rfl
  intro x _
  change additive ((c*u^j)*cubeSum (fun y : K => y⁻¹^j) s (fun i => u*h i) (u*x))=_
  rw [rescale,inv_pow,←mul_assoc,mul_assoc c,mul_inv_cancel₀ (pow_ne_zero _ hu),mul_one]

theorem sum_moments (j s : ℕ) :
    (∑ c : K,powerMoment j s c) = (Fintype.card K:ℤ)*(zeroes K j s:ℤ) := by
  classical
  unfold powerMoment zeroes
  rw [sum_comm]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro h _
  rw [sum_comm]
  simp_rw [mul_comm _ (cubeSum _ s h _),orthogonal]
  simp [sum_ite,mul_comm]

theorem cube_mass (j s : ℕ) (c : K) :
    mass (fun x : K => additive (c*x⁻¹^j)) s = powerMoment j s c := by
  unfold mass powerMoment
  simp only [Green51ReducedTrace.trace_product,Green51ReducedTrace.cube_scaled]

theorem moment_nonnegative (j s : ℕ) (c : K) : 0 ≤ powerMoment j (s+1) c := by
  rw [←cube_mass]
  exact nonnegative_successor _ _

end Green51ReciprocalPowers

#print axioms Green51ReciprocalPowers.rescale
#print axioms Green51ReciprocalPowers.moment_scale
#print axioms Green51ReciprocalPowers.sum_moments
#print axioms Green51ReciprocalPowers.cube_mass
#print axioms Green51ReciprocalPowers.moment_nonnegative
