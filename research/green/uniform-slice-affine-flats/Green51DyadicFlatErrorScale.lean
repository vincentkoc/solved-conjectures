import Green51SliceFlatParameters
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Comparing square-root sample concentration with the flat-counting scale -/

open scoped Pointwise

open Filter Topology Real
namespace Green51UniformSliceFlatLaw

theorem exponential_vs_quadratic {a C : ℝ} (ap : 0<a) (cp : 0<C) : ∀ᶠ k : ℕ in atTop,
    C*exp (-a*(2:ℝ)^k) ≤ ((2:ℝ)^(100*k^2))⁻¹ := by
  let b := |log C|+100*log 2+1
  have logp : 0<log 2 := log_pos (by norm_num)
  have bp : 0<b := by dsimp [b];positivity
  have rate := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)).eventually_lt_const (div_pos ap bp)
  filter_upwards [rate,eventually_ge_atTop 1] with k h hk
  have pp : 0 < (2:ℝ)^k := by positivity
  have cross := (div_lt_div_iff₀ pp bp).mp h
  have one : 1 ≤ (k:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hk)
  have margin : log C+((100*k^2:ℕ):ℝ)*log 2 ≤ a*2^k := by
    push_cast
    dsimp only [b] at cross
    nlinarith only [cross,one,le_abs_self (log C),mul_le_mul_of_nonneg_right one (abs_nonneg (log C))]
  calc _ = exp (log C-a*2^k) := by rw [exp_sub,exp_log cp,neg_mul,exp_neg,div_eq_mul_inv]
       _ ≤ exp (-((100*k^2:ℕ):ℝ)*log 2) := exp_le_exp.mpr (by linarith only [margin])
       _ = _ := by rw [neg_mul,exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]

theorem flat_exponent_budget {k j : ℕ} (one : 1≤k) (odd : j≤1) :
    (2*k+j)*(slice_cut (2*k+j)/8)+k ≤ 100*k^2 := by
  let n := 2*k+j
  have lg : Nat.log 2 n ≤ n := Nat.log_le_self ..
  have ll := Nat.log_le_self 2 (Nat.log 2 n+1)
  have cap : slice_cut n ≤ 2*n+16 := by
    dsimp only [slice_cut,Green51RectangularGraphFlats.block_dim,Green51SparseFlatMatchings.cut_dim]
    omega
  have nsmall : n ≤ 3*k := by dsimp [n];omega
  have v : slice_cut n/8 ≤ 22*k := by omega
  have prod := Nat.mul_le_mul nsmall v
  change n*(slice_cut n/8)+k ≤ 100*k^2
  nlinarith only [prod,Nat.mul_le_mul_left k one]

end Green51UniformSliceFlatLaw

#print axioms Green51UniformSliceFlatLaw.exponential_vs_quadratic
#print axioms Green51UniformSliceFlatLaw.flat_exponent_budget
