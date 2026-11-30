import Mathlib

/-! Monic quadratic labels with nonzero discriminant. -/

namespace Green74SquarefreeQuadraticLabels

open Polynomial

variable {K : Type*} [Field K]

/-- Completing the square parametrizes all monic separable quadratics in odd
characteristic by a centre and a nonzero offset. -/
noncomputable def form (u v : K) : K[X] := (X-C u)^2-C v

theorem coefficients (u v : K) :
    form u v = C 1*X^2+C (-(2*u))*X+C (u^2-v) := by
  simp only [form,map_one,map_neg,map_mul,map_ofNat,map_sub,map_pow]
  ring

theorem degree (u v : K) : (form u v).natDegree=2 := by
  rw [coefficients,natDegree_quadratic one_ne_zero]

theorem monic (u v : K) : (form u v).Monic := by
  rw [Monic,coefficients,leadingCoeff_quadratic one_ne_zero]

theorem injective (two : (2:K) ≠ 0) {u v w z : K} (h : form u v=form w z) :
    u=w ∧ v=z := by
  rw [coefficients,coefficients] at h
  have one := congrArg (fun T : K[X] => T.coeff 1) h
  have zero := congrArg (fun T : K[X] => T.coeff 0) h
  simp [coeff_X_pow, -map_pow, -map_sub, -map_neg, -map_mul] at one zero
  have e : u=w := one.resolve_right two
  exact ⟨e,by simpa [e] using zero⟩

theorem squarefree (two : (2:K) ≠ 0) (u v : K) (nz : v ≠ 0) : Squarefree (form u v) := by
  apply Separable.squarefree
  let T : K[X] := X-C u
  have d : derivative (form u v) = 2*T := by
    simp [form,T,derivative_pow,map_ofNat C 2]
  have i₂ : C ((2:K)⁻¹) * (2 : K[X]) = 1 := by
    simp only [← map_ofNat C 2,← map_mul,inv_mul_cancel₀ two,map_one]
  have iv : C v⁻¹*C v = 1 := by rw [← map_mul,inv_mul_cancel₀ nz,map_one]
  refine ⟨-C v⁻¹,C v⁻¹*C ((2:K)⁻¹)*T,?_⟩
  rw [d]
  change -C v⁻¹*(T^2-C v)+(C v⁻¹*C (2:K)⁻¹*T)*(2*T)=1
  linear_combination iv + (C v⁻¹*T^2)*i₂

end Green74SquarefreeQuadraticLabels

#print axioms Green74SquarefreeQuadraticLabels.form
#print axioms Green74SquarefreeQuadraticLabels.coefficients
#print axioms Green74SquarefreeQuadraticLabels.degree
#print axioms Green74SquarefreeQuadraticLabels.monic
#print axioms Green74SquarefreeQuadraticLabels.injective
#print axioms Green74SquarefreeQuadraticLabels.squarefree
