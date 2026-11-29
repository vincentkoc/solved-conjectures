import ThetaSuperlogGridBudget
import ThetaLogarithmicDepthBudget

/-! Arithmetic form, logarithmic shift, and admissibility of the explicit return depth. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaSuperlogDepthSchedule
open ThetaSlowReturnParameters ThetaSuperlogGridBudget ThetaLogarithmicDepthBudget

def parameter (p : ℕ) : ℝ := √(log p)
def size (p : ℕ) : ℝ := log p * log (log p) / (4*cost)
def depth (p : ℕ) := ⌊size p⌋₊

theorem parameter_top : Tendsto parameter atTop atTop := tendsto_sqrt_atTop.comp log_top

theorem size_top : Tendsto size atTop atTop :=
  (log_top.atTop_mul_atTop₀ (tendsto_log_atTop.comp log_top)).atTop_div_const
    (show 0 < 4*cost by linarith only [cost_pos])

theorem depth_top : Tendsto depth atTop atTop := tendsto_nat_floor_atTop.comp size_top

theorem parameter_eq {p : ℕ} (hp : 1 < p) :
    exp ((parameter p)^2) = p ∧ limitDepth (parameter p) = depth p := by
  have h₁ : (1 : ℝ)<p := by exact_mod_cast hp
  have h := (log_pos h₁).le
  have he : (parameter p)^2 = log p := Real.sq_sqrt h
  constructor
  · rw [he,exp_log (zero_lt_one.trans h₁)]
  · unfold limitDepth depth size
    congr 1
    rw [he,parameter,log_sqrt h]
    ring

theorem shift :
    Tendsto (fun p => log (depth p) - log (log p) - log (log (log p))) atTop (𝓝 (-log (4*cost))) := by
  have ratio : Tendsto (fun p => (depth p : ℝ)/size p) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp size_top
  have lr := (continuousAt_log one_ne_zero).tendsto.comp ratio
  rw [log_one] at lr
  have h := lr.sub_const (log (4*cost))
  rw [zero_sub] at h
  apply h.congr'
  filter_upwards [depth_top.eventually_gt_atTop 0,log_top.eventually_gt_atTop 1] with p hp hu
  have hlog : 0 < log (log p) := log_pos hu
  have hk : 0 < 4*cost := by linarith only [cost_pos]
  have hs : 0 < size p := div_pos (mul_pos (zero_lt_one.trans hu) hlog) hk
  change log ((depth p : ℝ)/size p) - log (4*cost) = _
  rw [log_div (by exact_mod_cast hp.ne' : (depth p : ℝ) ≠ 0) hs.ne',size,
    log_div (mul_pos (zero_lt_one.trans hu) hlog).ne' hk.ne',log_mul (zero_lt_one.trans hu).ne' hlog.ne']
  ring

theorem eligible : ∀ᶠ p : ℕ in atTop, depth p * depth p ≤ p := by
  have hk : 0 < 4*cost := by linarith only [cost_pos]
  have ht := ((isLittleO_pow_exp_atTop (n := 4)).tendsto_div_nhds_zero.const_mul ((4*cost)⁻¹^2)).comp log_top
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (by norm_num : (0 : ℝ)<1),log_top.eventually_gt_atTop 1,
    eventually_gt_atTop (1 : ℕ)] with p hh hu h₁
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog := log_pos hu
  have hf : (depth p : ℝ) ≤ (log p)^2/(4*cost) := by
    apply (Nat.floor_le (div_nonneg (mul_nonneg (zero_lt_one.trans hu).le hlog.le) hk.le)).trans
    apply div_le_div_of_nonneg_right _ hk.le
    simpa only [pow_two] using mul_le_mul_of_nonneg_left (show log (log p) ≤ log p by
      linarith only [log_le_sub_one_of_pos (zero_lt_one.trans hu)]) (zero_lt_one.trans hu).le
  change (4*cost)⁻¹^2*((log (p : ℝ))^4/exp (log p)) < 1 at hh
  rw [exp_log hp,← mul_div_assoc,div_lt_one hp] at hh
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (depth p)) hf 2
  have he : (depth p : ℝ)*(depth p : ℝ) ≤ p := by
    calc
      _ = (depth p : ℝ)^2 := (pow_two _).symm
      _ ≤ _ := hs
      _ = (4*cost)⁻¹^2*(log p)^4 := by ring
      _ ≤ _ := hh.le
  exact_mod_cast he

#print axioms parameter_eq
#print axioms shift
#print axioms eligible
end Arxiv.«2501.03234».ThetaSuperlogDepthSchedule
