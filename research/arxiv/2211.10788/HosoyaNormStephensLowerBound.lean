import HosoyaStephensRationalBounds

/-! A movable rational lower bound for the corrected Stephens constant. -/
namespace Arxiv.«2211.10788».FormIndexSupport
open Filter Topology HosoyaSplitDensity
open scoped Classical
noncomputable section

theorem prefix_lower_tail {J m : ℕ} (jp : 0 < J) (jm : J ≤ m) :
    stephensPrefix J-1/(J:ℝ)+1/(m:ℝ) ≤ stephensPrefix m := by
  induction m,jm using Nat.le_induction with
  | base => linarith
  | succ m hm ih =>
    have b := step_estimate (k:=m+1) (by omega)
    have cost := mul_le_mul_of_nonneg_right (prefix_bounds m).2 b.1
    rw [one_mul] at cost
    rw [show stephensPrefix (m+1)=stephensPrefix m*stephensStep (m+1) from Finset.prod_range_succ ..]
    push_cast at b ⊢
    rw [add_sub_cancel_right] at b
    linarith only [ih,b.2,cost]

theorem stephens_lower_prefix {J : ℕ} (jp : 0 < J) : stephensPrefix J-1/(J:ℝ) ≤ stephens := by
  apply ge_of_tendsto prefix_limit
  filter_upwards [eventually_ge_atTop J] with m jm
  linarith only [prefix_lower_tail jp jm,show (0:ℝ) ≤ 1/m by positivity]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem corrected_stephens_lower : (575/1000:ℝ)<(1573727/1569610:ℝ)*stephens := by
  have check : (575/1000:ℚ)<(1573727/1569610:ℚ)*(rationalPrefix 512-1/512) := by decide +kernel
  have v := Rat.cast_lt (K:=ℝ) |>.mpr check
  push_cast at v
  rw [rational_prefix] at v
  have lower := stephens_lower_prefix (by decide : 0 < 512)
  push_cast at lower
  linarith only [v,lower]

#print axioms stephens_lower_prefix
#print axioms corrected_stephens_lower
end
end Arxiv.«2211.10788».FormIndexSupport
