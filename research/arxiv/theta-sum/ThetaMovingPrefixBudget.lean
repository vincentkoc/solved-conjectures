import ThetaExplicitPrefixDepth
import ThetaPrefixAlphabetLoss

/-! A vanishing absolute error at a depth growing with the odd denominator. -/
noncomputable section
open Filter Topology
namespace Arxiv.«2501.03234».ThetaMovingPrefixBudget
open ThetaExplicitPrefixDepth ThetaPrefixAlphabetLoss

def error (t p : ℕ) : ℝ := (t : ℝ)/(2*p) +
  (t : ℝ)*((t : ℝ)*(4/3)*cutoff (t^3) + (words t : ℝ)*(2/p))

lemma count_ge {t : ℕ} (ht : 0 < t) : t ≤ words t := by
  have he : t ≤ t^3 := le_self_pow (by omega : 1 ≤ t) (by decide)
  have h : t ≤ 2*t^3 := by omega
  exact h.trans (le_self_pow (ht.trans_le h) ht.ne')

lemma error_bound {t p : ℕ} (ht : 0 < t) (hp : 0 < p) :
    error t p ≤ 1/(t : ℝ)+3*((t : ℝ)*words t/p) := by
  have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hw : (1 : ℝ) ≤ words t := by exact_mod_cast ht.trans_le (count_ge ht)
  have hh : (t : ℝ)*((t : ℝ)*(4/3)*cutoff (t^3)) ≤ 1/(t : ℝ) := by
    unfold cutoff
    push_cast
    rw [← div_eq_mul_inv, ← mul_div_assoc,div_le_div_iff₀ (by positivity) ht']
    nlinarith [show 0 ≤ (t : ℝ)^3 by positivity]
  have hj : (t : ℝ)/(2*p) ≤ (t : ℝ)*words t / p := by
    rw [div_le_div_iff₀ (by positivity) hpos]
    nlinarith [mul_nonneg (mul_nonneg ht'.le hpos.le) (sub_nonneg.mpr hw), mul_pos ht' hpos]
  unfold error
  calc
    _ = (t : ℝ)/(2*p) + (t : ℝ)*((t : ℝ)*(4/3)*cutoff (t^3)) + 2*((t : ℝ)*words t/p) := by ring
    _ ≤ _ := by linarith

theorem vanishes : Tendsto (fun p => error (depth p) p) atTop (𝓝 0) := by
  have ht : Tendsto (fun p => (depth p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp depth_top
  have hs := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht
  have hsum := hs.add (budget.const_mul 3)
  simp only [mul_zero,add_zero] at hsum
  apply squeeze_zero' (Eventually.of_forall fun p => by unfold error cutoff; positivity) _ hsum
  filter_upwards [depth_top.eventually_gt_atTop 0,eventually_gt_atTop (0 : ℕ)] with p ht hp
  exact error_bound ht hp

theorem eligible : ∀ᶠ p : ℕ in atTop, depth p * depth p ≤ p := by
  filter_upwards [budget.eventually_lt_const (by norm_num : (0 : ℝ)<1),depth_top.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℕ)] with p h ht hp
  have he := (div_lt_iff₀ (Nat.cast_pos.mpr hp : (0 : ℝ)<p)).mp h
  have hraw : depth p * words (depth p) ≤ p := by exact_mod_cast (by simpa using he.le : (depth p : ℝ)*words (depth p) ≤ p)
  exact (Nat.mul_le_mul_left _ (count_ge ht)).trans hraw

#print axioms vanishes
#print axioms eligible

end Arxiv.«2501.03234».ThetaMovingPrefixBudget
