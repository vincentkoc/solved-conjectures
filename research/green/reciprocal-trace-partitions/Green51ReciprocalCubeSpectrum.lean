import Green51InverseKernelTranslations
import Green51TracePairOrthogonality

/-! # Scaling the character moments of inversion -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs
open scoped BigOperators Classical

namespace Green51ReciprocalCubes

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def moment (s : ℕ) (c : K) : ℤ :=
  ∑ h : Fin s → K, ∑ x : K, additive (c*cubeSum (fun y : K => y⁻¹) s h x)

noncomputable def zeroCount (K : Type*) [Field K] [CharP K 2] [Fintype K] (s : ℕ) : ℕ :=
  ∑ h : Fin s → K, (univ.filter (fun x => cubeSum (fun y : K => y⁻¹) s h x=0)).card

private def scale (u : Kˣ) : K ≃ K where
  toFun x := (u:K)*x
  invFun x := (↑(u⁻¹):K)*x
  left_inv x := by simp [←mul_assoc]
  right_inv x := by simp [←mul_assoc]

theorem moment_invariant (s : ℕ) {c : K} (hc : c≠0) : moment s c=moment s (1:K) := by
  classical
  let u : Kˣ := Units.mk0 c hc
  let e : (Fin s → K) ≃ (Fin s → K) := Equiv.arrowCongr (Equiv.refl _) (scale u)
  unfold moment
  rw [←e.sum_comp (fun h => ∑ x : K, additive (c*cubeSum (fun y : K => y⁻¹) s h x))]
  apply sum_congr rfl
  intro h _
  rw [←(scale u).sum_comp (fun x : K => additive (c*cubeSum (fun y : K => y⁻¹) s (e h) x))]
  apply sum_congr rfl
  intro x _
  change additive (c*cubeSum (fun y : K => y⁻¹) s (fun i => c*h i) (c*x))=_
  rw [inverse_scaling,←mul_assoc,mul_inv_cancel₀ hc,one_mul]

theorem orthogonal_moment (s : ℕ) :
    (∑ c : K,moment s c)=(Fintype.card K:ℤ)*(zeroCount K s:ℤ) := by
  classical
  unfold moment zeroCount
  rw [sum_comm]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro h _
  rw [sum_comm]
  simp_rw [mul_comm _ (cubeSum _ s h _),orthogonal]
  simp [sum_ite,mul_comm]

theorem zero_frequency (s : ℕ) :
    moment s (0:K)=(Fintype.card K:ℤ)^(s+1) := by
  classical
  simp [moment,additive,sign_zero,Fintype.card_fun,pow_succ]

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.moment_invariant
#print axioms Green51ReciprocalCubes.orthogonal_moment
#print axioms Green51ReciprocalCubes.zero_frequency
