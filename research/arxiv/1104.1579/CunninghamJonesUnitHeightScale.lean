import CunninghamJonesIntegralNodeHeights
import CunninghamJonesFactorCoefficientHeights

/-! An integer, depending only on the degree, bounding the logarithmic height of the S-unit ratio. -/
namespace CunninghamChain.JonesUnitEquations
open Height Polynomial Real
open scoped Polynomial

def evalScale (j : ℕ) := j.factorial*j + j*(j.factorial*(2*j+3)+j*(3*j.factorial))
def ratioScale (j : ℕ) := 2+4*evalScale j

theorem node_eval_height {j t : ℕ} {A B : ℤ[X]} (bm : B.Monic) (lt : A.natDegree<j)
    (fac : A*B=jonesSumPolynomial (jonesConstant t) j) (i : Node j) :
    logHeight₁ (aeval (point i) A)≤(evalScale j:ℝ)*(t+1) := by
  let w:ℝ:=totalWeight (Tower j)
  let f:ℝ:=j.factorial
  have hj : 0<j := by omega
  have w0 : 0≤w := by dsimp [w];positivity
  have f0 : 0≤f := by dsimp [f];positivity
  have wf : w≤f := by dsimp [w,f];exact_mod_cast (NumberField.totalWeight_eq_finrank (Tower j)).le.trans (tower_degree_le hj)
  have lg : 0≤log (j:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤j by omega))
  have lj : log (j:ℝ)≤j := by linarith [Real.log_le_sub_one_of_pos (show 0<(j:ℝ) by exact_mod_cast hj)]
  have l2 : log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have top:=height_eval_le lt (factor_coeff_bound bm lt fac) (node_height_uniform hj i) (by positivity)
  push_cast at top
  apply top.trans
  unfold evalScale
  push_cast
  change w*log j+j*(w*((t:ℝ)+2*j+2)*log 2+j*(3*f))≤_
  have k : (t:ℝ)+2*j+2≤(2*j+3)*((t:ℝ)+1) := by
    nlinarith only [mul_nonneg (show (0:ℝ)≤t by positivity) (show (0:ℝ)≤2*j+2 by positivity)]
  have T : 1≤(t:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) t]
  have c : w*((t:ℝ)+2*j+2)*log 2 ≤ f*((2*j+3)*((t:ℝ)+1)) :=
    (mul_le_of_le_one_right (mul_nonneg w0 (by positivity)) l2).trans (mul_le_mul wf k (by positivity) f0)
  have a := (mul_le_mul wf lj lg f0).trans (le_mul_of_one_le_right (mul_nonneg f0 (Nat.cast_nonneg j)) T)
  have v := le_mul_of_one_le_right (show 0≤(j:ℝ)*(3*f) by positivity) T
  calc
    _ ≤ (f*j)*((t:ℝ)+1)+j*(f*((2*j+3)*((t:ℝ)+1))+(j*(3*f))*((t:ℝ)+1)) :=
      add_le_add a (mul_le_mul_of_nonneg_left (add_le_add c v) (by positivity))
    _ = _ := by dsimp [f];ring

theorem ratio_height {j t : ℕ} {A B : ℤ[X]} (bm : B.Monic) (lt : A.natDegree<j)
    (fac : A*B=jonesSumPolynomial (jonesConstant t) j) (i h : Node j) :
    2+2*logHeight₁ (aeval (point i) A/aeval (point h) A) ≤ (ratioScale j:ℝ)*(t+1) := by
  have hi:=node_eval_height bm lt fac i
  have hh:=node_eval_height bm lt fac h
  have m:=logHeight₁_mul_le (aeval (point i) A) ((aeval (point h) A)⁻¹)
  rw [←div_eq_mul_inv,logHeight₁_inv] at m
  unfold ratioScale
  push_cast
  nlinarith only [hi,hh,m,show 0≤(t:ℝ) by positivity]

#print axioms ratio_height
end CunninghamChain.JonesUnitEquations
