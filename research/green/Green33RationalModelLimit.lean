import Green33RationalSquareModel
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt

/-! Rational square-root models have a fixed denominator and vanishing
error in the square root of the size polynomial. -/
namespace Green33PolynomialRigidity
open Polynomial Filter
open scoped Topology nonZeroDivisors

theorem clear_denominator (B:ℚ[X]) :
    ∃ d:ℤ,d≠0 ∧ ∃ P:ℤ[X],P.map (Int.castRingHom ℚ)=C (d:ℚ)*B := by
  obtain ⟨d,hd,eq⟩:=IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) B
  refine ⟨d,mem_nonZeroDivisors_iff_ne_zero.mp hd,IsLocalization.integerNormalization (nonZeroDivisors ℤ) B,?_⟩
  ext j
  have h:=congrArg (fun P:ℚ[X]=>P.coeff j) eq
  simpa [coeff_smul,zsmul_eq_mul] using h

/-- When deg(A−aB²)<deg B and the leading coefficient of B is positive,
sqrt(A(x)) is asymptotic to sqrt(a)B(x) with additive error tending to zero. -/
theorem root_model_limit (A B:ℝ[X]) (a:ℝ) (ap:0<a) (bl:0<B.leadingCoeff)
    (bd:0<B.natDegree) (error:(A-C a*B^2).natDegree<B.natDegree) :
    Tendsto (fun x:ℝ=>Real.sqrt (A.eval x)-Real.sqrt a*B.eval x) atTop (𝓝 0) := by
  let R:=A-C a*B^2
  have bn:B≠0:=leadingCoeff_ne_zero.mp bl.ne'
  have ed:R.degree<B.degree:=by
    rw [degree_eq_natDegree bn];exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr error)
  have rem:=div_tendsto_atTop_zero_of_degree_lt R B ed
  have eg (x:ℝ):R.eval x=A.eval x-a*(B.eval x)^2:=by simp [R]
  have bg:=B.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp bd) bl.le
  have pos:=bg.eventually_gt_atTop 0
  have ag:∀ᶠ x:ℝ in atTop,0<A.eval x:=by
    filter_upwards [bg.eventually_gt_atTop (1/a),rem.eventually_const_lt (by norm_num : (-1:ℝ)<0),pos] with x big small bp
    have lo:= (lt_div_iff₀ bp).mp small
    rw [eg] at lo
    have high:= (div_lt_iff₀ ap).mp big
    nlinarith only [lo,mul_lt_mul_of_pos_right high bp]
  have bound:∀ᶠ x:ℝ in atTop,|Real.sqrt (A.eval x)-Real.sqrt a*B.eval x|≤|R.eval x/B.eval x|/Real.sqrt a:=by
    filter_upwards [ag,pos] with x ax bx
    have sp:=Real.sqrt_pos.mpr ap
    have eq:(Real.sqrt (A.eval x)-Real.sqrt a*B.eval x)*(Real.sqrt (A.eval x)+Real.sqrt a*B.eval x)=R.eval x:=by
      rw [eg];nlinarith only [Real.sq_sqrt ax.le,congrArg (fun t:ℝ=>t*(B.eval x)^2) (Real.sq_sqrt ap.le)]
    have ab:=congrArg abs eq
    rw [abs_mul,abs_of_nonneg (show 0≤Real.sqrt (A.eval x)+Real.sqrt a*B.eval x by positivity)] at ab
    rw [abs_div,abs_of_pos bx]
    apply (le_div_iff₀ sp).mpr
    apply (le_div_iff₀ bx).mpr
    nlinarith only [ab,mul_nonneg (abs_nonneg (Real.sqrt (A.eval x)-Real.sqrt a*B.eval x)) (Real.sqrt_nonneg (A.eval x))]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) bound
  simpa using rem.abs.div_const (Real.sqrt a)

#print axioms clear_denominator
#print axioms root_model_limit
end Green33PolynomialRigidity
