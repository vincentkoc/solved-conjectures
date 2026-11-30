import GoormaghtighTruncatedSquare
import GoormaghtighSquareGap

/-! # A uniform bound on the smaller base of an odd-length collision -/

namespace Goormaghtigh.OddLength
open Finset

private theorem repunit_budget (x k : ℕ) (hx : 2 ≤ x) :
    x*repunit x k ≤ 2*x^k := by
  induction k with
  | zero => simp [repunit]
  | succ k ih =>
    have step : repunit x (k+1)=repunit x k+x^k := sum_range_succ _ _
    rw [step,mul_add,pow_succ]
    nlinarith only [ih,Nat.mul_le_mul_right (x^k) hx]

private theorem leading_term (x k : ℕ) : (x:ℚ)^k ≤ truncation x k := by
  induction k with
  | zero => norm_num [truncation,numerator,scale]
  | succ k ih =>
    have h : 0 ≤ coeff (k+1) := by dsimp [coeff];positivity
    rw [truncation_succ,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg x : (0:ℚ) ≤ x),h]

/-- The approximation falls below the square root by at most one inverse base. -/
theorem sqrt_error (x k : ℕ) (hx : 2 ≤ x) :
    let s := Real.sqrt (repunit x (2*k+1))
    let p : ℝ := truncation x k
    0 ≤ s-p ∧ (x:ℝ)*(s-p)≤1 := by
  dsimp only
  let s := Real.sqrt (repunit x (2*k+1))
  let p : ℝ := truncation x k
  change 0 ≤ s-p ∧ (x:ℝ)*(s-p)≤1
  have squ : s^2=(repunit x (2*k+1):ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have sn : 0 ≤ s := Real.sqrt_nonneg _
  have low : p^2≤(repunit x (2*k+1):ℝ) := by dsimp [p]; exact_mod_cast (square_bounds x k).1
  have high : (repunit x (2*k+1):ℝ) ≤ p^2+repunit x k := by dsimp [p]; exact_mod_cast (square_bounds x k).2
  have lead : (x:ℝ)^k ≤ p := by dsimp [p]; exact_mod_cast leading_term x k
  have xp : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have pp : 0 < p := (pow_pos xp k).trans_le lead
  have le : p ≤ s := by
    by_contra! h
    nlinarith only [squ,low,mul_pos (sub_pos.mpr h) (show 0 < p+s by linarith)]
  refine ⟨sub_nonneg.mpr le,?_⟩
  apply (mul_le_mul_iff_left₀ (show 0 < s+p by linarith)).mp
  calc
    _ = (x:ℝ)*(s^2-p^2) := by ring
    _ ≤ (x:ℝ)*repunit x k := by gcongr;linarith
    _ ≤ 2*(x:ℝ)^k := by exact_mod_cast repunit_budget x k hx
    _ ≤ 1*(s+p) := by linarith

/-- If the longer odd repunit has base x ≤ y, then x ≤ 4^k for length 2k+1. -/
theorem smaller_base {x y k l : ℕ} (hx : 2 ≤ x) (xy : x ≤ y) (lt : l < k)
    (eq : repunit x (2*k+1)=repunit y (2*l+1)) : x≤4^k := by
  let s := Real.sqrt (repunit x (2*k+1))
  let p : ℝ := truncation x k
  let q : ℝ := truncation y l
  have ep := sqrt_error x k hx
  have eq' := sqrt_error y l (hx.trans xy)
  dsimp only at ep eq'
  rw [←eq] at eq'
  change 0 ≤ s-p ∧ (x:ℝ)*(s-p)≤1 at ep
  change 0 ≤ s-q ∧ (y:ℝ)*(s-q)≤1 at eq'
  have xr : (x:ℝ) ≤ y := by exact_mod_cast xy
  have hq := (mul_le_mul_of_nonneg_right xr eq'.1).trans eq'.2
  have xp : (0:ℝ) ≤ x := Nat.cast_nonneg _
  have err : (x:ℝ)*|p-q|≤1 := by
    rw [←abs_of_nonneg xp,←abs_mul,abs_le]
    constructor <;> nlinarith only [hq,ep.2,mul_nonneg xp ep.1,mul_nonneg xp eq'.1]
  have grid : 1≤(4:ℝ)^k*|p-q| := by dsimp [p,q]; exact_mod_cast truncation_gap lt x y
  have result : (x:ℝ)≤(4:ℝ)^k := calc
    _ ≤ x*((4:ℝ)^k*|p-q|) := le_mul_of_one_le_right xp grid
    _ = (4:ℝ)^k*(x*|p-q|) := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left err (by positivity : 0≤(4:ℝ)^k)
  exact_mod_cast result

end Goormaghtigh.OddLength

#print axioms Goormaghtigh.OddLength.sqrt_error
#print axioms Goormaghtigh.OddLength.smaller_base
