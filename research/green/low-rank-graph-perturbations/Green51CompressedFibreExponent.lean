import Green51ConditionedInverseCubicPhase

/-! # Exponent budgets for a growing number of fibres -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51ReciprocalCubes Green53PolynomialColours
open scoped Classical BigOperators

namespace Green51CompressedCubicRows

theorem square_envelope {q C z : ℝ} (size : 2 ≤ q) (cp : 0 ≤ C) (zp : 0 ≤ z)
    (budget : z ≤ (2*Real.sqrt q+C)/(q-1)) :
    q*z^2 ≤ (4+2*C)^2 := by
  have qpos : 0 < q := by linarith
  have sp := Real.sqrt_nonneg q
  have sq := Real.sq_sqrt qpos.le
  have one : 1 ≤ Real.sqrt q := by nlinarith
  have tail := (le_div_iff₀ (by linarith : 0 < q-1)).mp budget
  have coarse : z*q ≤ (4+2*C)*Real.sqrt q := by
    nlinarith only [tail, mul_nonneg zp (by linarith : 0 ≤ q-2),mul_nonneg cp (sub_nonneg.mpr one)]
  have square := pow_le_pow_left₀ (mul_nonneg zp qpos.le) coarse 2
  rw [mul_pow,mul_pow,sq] at square
  apply le_of_mul_le_mul_right (a := q) _ qpos
  nlinarith only [square]

theorem fibre_square_budget {K V : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
    [AddCommGroup V] [Module F V] [Fintype V] [Fintype (Module.Dual F V)]
    (L : K → V) (P : K → F) (d : ℕ) (degree : ∀ l : Module.Dual F V,Degree d (fun x => P x+l (L x)))
    (v : V) {a b : K} (active : a≠0 ∨ b≠0) :
    (Fintype.card K:ℝ)*
      |(cellSum L (fun x : K => additive (phase a b x)*sign (P x)) v:ℝ)/(Fintype.card K:ℝ)|^(2^(d+2))
      ≤ (4+2*(zeroCost d:ℝ))^2 := by
  have two : (2:ℝ) ≤ Fintype.card K := by
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card (α := K))
  have bound := square_envelope two (Nat.cast_nonneg _) (pow_nonneg (abs_nonneg _) _)
    (mixed_fibre_bound L P d degree v active)
  rwa [←pow_mul,←pow_succ] at bound

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.square_envelope
#print axioms Green51CompressedCubicRows.fibre_square_budget
