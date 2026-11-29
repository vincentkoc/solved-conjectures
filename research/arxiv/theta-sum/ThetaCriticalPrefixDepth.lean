import ThetaMovingPrefixBudget

/-! Growing-depth grid budget with two log-log units per digit. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaCriticalPrefixDepth
open ThetaExplicitPrefixDepth

def size (u : ℝ) : ℝ := exp u/(2*u)
def fuel (u : ℝ) : ℕ := ⌊size u⌋₊
def cap (u : ℝ) : ℕ := (fuel u)^2*⌊u⌋₊
def number (u : ℝ) : ℕ := (2*cap u)^fuel u
def chosen (p : ℕ) := fuel (log (log p))

theorem size_top : Tendsto size atTop atTop := by
  have h := (tendsto_exp_div_pow_atTop 1).atTop_div_const (show 0 < (2 : ℝ) by norm_num)
  apply h.congr
  intro u
  simp [size,div_div,mul_comm]
theorem fuel_top : Tendsto fuel atTop atTop := tendsto_nat_floor_atTop.comp size_top
theorem chosen_top : Tendsto chosen atTop atTop := fuel_top.comp loglog_top

theorem log_shift :
    Tendsto (fun u : ℝ => log (fuel u)-u+log u) atTop (𝓝 (-log 2)) := by
  have ratio : Tendsto (fun u => (fuel u : ℝ)/size u) atTop (𝓝 1) := tendsto_nat_floor_div_atTop.comp size_top
  have lr := (continuousAt_log one_ne_zero).tendsto.comp ratio
  rw [log_one] at lr
  have h := lr.sub_const (log 2)
  rw [zero_sub] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),fuel_top.eventually_gt_atTop 0] with u hu ht
  have hs : 0 < size u := div_pos (exp_pos _) (by positivity)
  change log ((fuel u : ℝ)/size u)-log 2 = _
  rw [log_div (by exact_mod_cast ht.ne' : (fuel u : ℝ) ≠ 0) hs.ne']
  unfold size
  rw [log_div (exp_pos _).ne' (by positivity),log_mul (by norm_num) hu.ne',log_exp]
  ring

lemma count_bound {u : ℝ} (hu : 0 < u) (he : exp 1 ≤ 2*u) :
    (number u : ℝ) ≤ exp (exp u-(fuel u : ℝ)) := by
  let t : ℝ := fuel u
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have ht' : t*(2*u) ≤ exp u :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (show 0 ≤ size u by unfold size; positivity))
  have hcap : (cap u : ℝ) ≤ t^2*u := by
    unfold cap
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hu.le) (sq_nonneg _)
  have hb : 2*(cap u : ℝ) ≤ exp (2*u-1) := by
    rw [exp_sub,le_div_iff₀ (exp_pos _),two_mul u,exp_add]
    calc
      _ ≤ (2*(t^2*u))*(2*u) := mul_le_mul (by linarith) he (exp_nonneg _) (by positivity)
      _ = (t*(2*u))^2 := by ring
      _ ≤ _ := (pow_le_pow_left₀ (mul_nonneg ht (by positivity)) ht' 2).trans_eq (pow_two _)
  apply (show (number u : ℝ) ≤ (exp (2*u-1))^(fuel u) by
    unfold number; push_cast; exact pow_le_pow_left₀ (by positivity) hb _).trans
  rw [← exp_nat_mul,exp_le_exp]
  change t*(2*u-1) ≤ exp u-t
  linarith only [ht']

theorem cost_zero : Tendsto (fun u : ℝ => (fuel u : ℝ)*number u/exp (exp u)) atTop (𝓝 0) := by
  have ht : Tendsto (fun u : ℝ => (fuel u : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp fuel_top
  have small := (isLittleO_pow_exp_atTop (n := 1)).tendsto_div_nhds_zero.comp ht
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ small
  filter_upwards [eventually_ge_atTop (exp 1)] with u hu
  have hpos := (exp_pos 1).trans_le hu
  have h := count_bound hpos (by linarith)
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (exp_nonneg _)).trans_eq
  rw [exp_sub]
  change (fuel u : ℝ)*(exp (exp u)/exp (fuel u))/exp (exp u) = (fuel u : ℝ)^1/exp (fuel u)
  field_simp

theorem budget : Tendsto (fun p : ℕ =>
    (chosen p : ℝ)*number (log (log p))/(p : ℝ)) atTop (𝓝 0) := by
  apply (cost_zero.comp loglog_top).congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with p hp
  have hr : (1 : ℝ) < p := by exact_mod_cast hp
  change _/exp (exp (log (log p))) = _
  rw [exp_log (log_pos hr),exp_log (by linarith : 0 < (p : ℝ))]
  rfl

#print axioms log_shift
#print axioms budget

end Arxiv.«2501.03234».ThetaCriticalPrefixDepth
