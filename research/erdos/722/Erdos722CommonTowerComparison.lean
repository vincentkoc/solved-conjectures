import Erdos722QuadraticOverlapScale
import Erdos722CubicTowerPacking

/-! # Comparison at identical point orders in the cubic and quadratic Witt towers -/
namespace Erdos722.BlockRefinements
open Real
noncomputable section

/-- On shared orders from j=4 onwards, the new permitted overlap is at most half the cubic cutoff. -/
theorem common_order_overlap (j : ℕ) (hj : 4≤j) :
    (4^(3*j):ℕ)^2=(4^(2*j):ℕ)^3 ∧
    2*quadraticOverlap (3*j)≤relativeThreshold (2*j) := by
  have orders : (4^(3*j):ℕ)^2=(4^(2*j):ℕ)^3 := by
    rw [←pow_mul,←pow_mul];congr 1;ring
  refine ⟨orders,?_⟩
  have budget : 12288*j≤(16:ℕ)^j := by
    clear orders
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ];omega
  let u := (4:ℝ)^(2*j)
  have power : (16:ℝ)^j=u := by dsimp [u];rw [pow_mul];norm_num
  have pay : 12288*(j:ℝ)≤u := power ▸ (by exact_mod_cast budget)
  have jr : (4:ℝ)≤j := by exact_mod_cast hj
  have up : 4≤u := by linarith only [jr,pay]
  have pu : 0<u := by linarith
  have den : 0<(u-2)*(u-3) := mul_pos (by linarith) (by linarith)
  have dd : (u-2)*(u-3)≤u^2 := by linarith only [up]
  have threshold : 2/u^2 ≤ relativeThreshold (2*j) := by
    change 2/u^2≤(1+2*gapParameter (2*j))*(2/((u-2)*(u-3)))
    have gap := gap_nonneg (2*j)
    exact (div_le_div_of_nonneg_left (by norm_num) den dd).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  apply le_trans _ threshold
  unfold quadraticOverlap
  push_cast
  have e : ((4:ℝ)^(3*j))^2=u^3 := by dsimp only [u];exact_mod_cast orders
  rw [e]
  field_simp
  linarith only [pay]

#print axioms common_order_overlap
end
end Erdos722.BlockRefinements
