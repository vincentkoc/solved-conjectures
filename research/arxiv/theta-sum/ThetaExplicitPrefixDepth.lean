import Mathlib

/-! Explicit growing prefix depth at double-logarithmic scale. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaExplicitPrefixDepth

def smooth (u : ℝ) : ℝ := exp u/u^2
def level (u : ℝ) : ℕ := ⌊smooth u⌋₊
def depth (p : ℕ) := level (log (log p))
def words (t : ℕ) := (2*t^3)^t

theorem smooth_top : Tendsto smooth atTop atTop := tendsto_exp_div_pow_atTop 2
theorem level_top : Tendsto level atTop atTop := tendsto_nat_floor_atTop.comp smooth_top
theorem loglog_top : Tendsto (fun p : ℕ => log (log p)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
theorem depth_top : Tendsto depth atTop atTop := level_top.comp loglog_top

theorem log_scale : Tendsto (fun u : ℝ => log (level u)/u) atTop (𝓝 1) := by
  have ratio : Tendsto (fun u => (level u : ℝ)/smooth u) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp smooth_top
  have lr := (continuousAt_log one_ne_zero).tendsto.comp ratio
  rw [log_one] at lr
  have error := lr.div_atTop (show Tendsto (fun u : ℝ => u) atTop atTop from tendsto_id)
  have little : Tendsto (fun u : ℝ => log u/u) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have model := (tendsto_const_nhds (x := (1 : ℝ))).sub (little.const_mul 2)
  have total := error.add model
  simp only [mul_zero,sub_zero,zero_add] at total
  apply total.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),level_top.eventually_gt_atTop 0] with u hu hd
  have hpos : 0 < smooth u := div_pos (exp_pos _) (by positivity)
  have hd' : (0 : ℝ) < level u := by exact_mod_cast hd
  change log ((level u : ℝ)/smooth u)/u + (1-2*(log u/u)) = log (level u)/u
  rw [log_div hd'.ne' hpos.ne']
  unfold smooth
  rw [log_div (exp_pos _).ne' (by positivity),log_exp,log_pow]
  field_simp
  ring

theorem log_depth :
    Tendsto (fun p : ℕ => log (depth p) / log (log p)) atTop (𝓝 1) := log_scale.comp loglog_top

lemma count_bound {u : ℝ} (hu : 8 ≤ u) (ht : 0 < level u) :
    (words (level u) : ℝ) ≤ exp (exp u/2) := by
  let t : ℝ := level u
  have ht' : 0 < t := by dsimp [t]; exact_mod_cast ht
  have hs : t ≤ exp u/u^2 := Nat.floor_le (show 0 ≤ smooth u by unfold smooth; positivity)
  have hsq : 1 ≤ u^2 := by nlinarith [sq_nonneg (u-1)]
  have het : t ≤ exp u := hs.trans (div_le_self (exp_nonneg _) hsq)
  have hlog : log t ≤ u := by simpa using log_le_log ht' het
  have hcoef : log 2 + 3*log t ≤ u^2/2 := by
    have h2 := log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    nlinarith [mul_nonneg (show 0 ≤ u-8 by linarith) (show 0 ≤ u by linarith)]
  have he : t*(log 2+3*log t) ≤ exp u/2 := calc
    _ ≤ t*(u^2/2) := mul_le_mul_of_nonneg_left hcoef ht'.le
    _ ≤ (exp u/u^2)*(u^2/2) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by field_simp
  have hn : 0 < words (level u) := by unfold words; positivity
  apply (log_le_iff_le_exp (by exact_mod_cast hn)).mp
  unfold words
  push_cast
  rw [log_pow,log_mul (by norm_num) (by positivity),log_pow]
  exact he

theorem scaled_count :
    Tendsto (fun u : ℝ => (level u : ℝ)*(words (level u) : ℝ)/exp (exp u)) atTop (𝓝 0) := by
  have htop : Tendsto (fun u : ℝ => exp u/2) atTop atTop :=
    tendsto_exp_atTop.atTop_div_const (by norm_num)
  have small := ((isLittleO_pow_exp_atTop (n := 1)).tendsto_div_nhds_zero.comp htop).const_mul 2
  simp only [mul_zero] at small
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ small
  filter_upwards [eventually_ge_atTop (8 : ℝ),level_top.eventually_gt_atTop 0] with u hu ht
  have hs : (level u : ℝ) ≤ exp u/u^2 := Nat.floor_le (show 0 ≤ smooth u by unfold smooth; positivity)
  have hsq : 1 ≤ u^2 := by nlinarith [sq_nonneg (u-1)]
  have hd := hs.trans (div_le_self (exp_nonneg _) hsq)
  have hnum := mul_le_mul hd (count_bound hu ht) (Nat.cast_nonneg _) (exp_nonneg _)
  apply (div_le_div_of_nonneg_right hnum (exp_nonneg _)).trans_eq
  change exp u * exp (exp u/2) / exp (exp u) = 2*((exp u/2)^1/exp (exp u/2))
  rw [show exp (exp u) = exp (exp u/2)*exp (exp u/2) by rw [← exp_add]; congr 1; ring]
  field_simp

theorem budget :
    Tendsto (fun p : ℕ => (depth p : ℝ)*(words (depth p) : ℝ)/(p : ℝ)) atTop (𝓝 0) := by
  apply (scaled_count.comp loglog_top).congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with p hp
  have hr : (1 : ℝ) < p := by exact_mod_cast hp
  change _/exp (exp (log (log p))) = _
  rw [exp_log (log_pos hr),exp_log (by linarith : 0 < (p : ℝ))]
  rfl

#print axioms log_depth
#print axioms budget

end Arxiv.«2501.03234».ThetaExplicitPrefixDepth
