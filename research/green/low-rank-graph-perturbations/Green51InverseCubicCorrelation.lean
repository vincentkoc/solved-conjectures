import Green51MixedReciprocalMoment
import Green51ReciprocalPowerCorrelation

/-! # Reciprocal cubic-linear phases against Boolean polynomials -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51ReciprocalCubes Green53PolynomialColours
open scoped Classical BigOperators Topology

namespace Green51CompressedCubicRows

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

def zeroCost (d : ℕ) : ℕ := (2^(d+1)-1)*4+2^(d+1)

theorem mixed_flat_bound {a b : K} (active : a≠0 ∨ b≠0) (d : ℕ) (g : K → ℤ)
    (flat : ∀ h x,cubeProduct g (d+1) h x=1) :
    |((∑ x : K,additive (phase a b x)*g x:ℤ):ℝ)/(Fintype.card K:ℝ)|^(2^(d+1)) ≤
      (2*Real.sqrt (Fintype.card K:ℝ)+(zeroCost d:ℝ))/((Fintype.card K:ℝ)-1) := by
  let q : ℝ := Fintype.card K
  have one : 1 < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := K)
  by_cases az : a=0
  · have bn : b≠0 := active.resolve_left (not_not.mpr az)
    have base := Green51ReciprocalPowers.correlation_budget (by decide : 0 < 1) d bn g flat
    simp only [az,phase,zero_mul,zero_add,pow_one] at base ⊢
    apply base.trans
    apply div_le_div_of_nonneg_right _ (by change 0 ≤ q-1; linarith)
    have bound : Green51ReciprocalPowers.cost 1 d ≤ zeroCost d := by
      simp only [Green51ReciprocalPowers.cost,zeroCost,one_mul]
      omega
    have hr : (Green51ReciprocalPowers.cost 1 d:ℝ) ≤ (zeroCost d:ℝ) := by exact_mod_cast bound
    linarith [Real.sqrt_nonneg (Fintype.card K:ℝ)]
  · apply (phase_bound _ g d flat).trans
    change (phaseMoment a b (d+1):ℝ)/q^(d+1+1) ≤ (2*Real.sqrt q+(zeroCost d:ℝ))/(q-1)
    apply (div_le_div_iff₀ (pow_pos (by linarith) _) (by linarith)).mpr
    rw [mul_comm (phaseMoment a b (d+1):ℝ),mul_comm (2*Real.sqrt q+(zeroCost d:ℝ))]
    exact phase_moment_upper az b (d+1)

theorem mixed_polynomial_bound {a b : K} (active : a≠0 ∨ b≠0) (d : ℕ) (P : K → F)
    (degree : Degree d P) :
    |((∑ x : K,additive (phase a b x)*sign (P x):ℤ):ℝ)/(Fintype.card K:ℝ)|^(2^(d+1)) ≤
      (2*Real.sqrt (Fintype.card K:ℝ)+(zeroCost d:ℝ))/((Fintype.card K:ℝ)-1) :=
  mixed_flat_bound active d _ (boolean_flat d P degree)

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.mixed_flat_bound
#print axioms Green51CompressedCubicRows.mixed_polynomial_bound
