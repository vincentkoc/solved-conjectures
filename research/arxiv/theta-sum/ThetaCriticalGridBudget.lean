import ThetaCriticalPrefixDepth
import ThetaPrefixAlphabetLoss

/-! The finite alphabet rounding error at depth log p / (2 log log p). -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaCriticalGridBudget
open ThetaCriticalPrefixDepth ThetaExplicitPrefixDepth ThetaPrefixAlphabetLoss

def u (p : ℕ) : ℝ := log (log p)
def digits (p : ℕ) := cap (u p)
def error (p : ℕ) : ℝ := (chosen p : ℝ)/(2*p) +
  (chosen p : ℝ)*((chosen p : ℝ)*(4/3)*cutoff (digits p) + (number (u p) : ℝ)*(2/p))

lemma digit_bound {p : ℕ} (ht : 0 < chosen p) (hj : 0 < ⌊u p⌋₊) :
    chosen p ≤ digits p := by
  have h₁ : chosen p ≤ (chosen p)^2 := le_self_pow ht (by decide)
  exact h₁.trans (Nat.le_mul_of_pos_right _ hj)

lemma count_ge {p : ℕ} (ht : 0 < chosen p) (hj : 0 < ⌊u p⌋₊) :
    chosen p ≤ number (u p) := by
  have h := digit_bound ht hj
  have hh : chosen p ≤ 2*digits p := by omega
  exact hh.trans (le_self_pow (ht.trans_le hh) ht.ne')

theorem floor_top : Tendsto (fun p : ℕ => ⌊u p⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp loglog_top

lemma error_bound {p : ℕ} (ht : 0 < chosen p) (hj : 0 < ⌊u p⌋₊) (hp : 0 < p) :
    error p ≤ 1/(⌊u p⌋₊ : ℝ) + 3*((chosen p : ℝ)*number (u p)/p) := by
  have hpos := (Nat.cast_pos.mpr hp : (0 : ℝ) < p)
  have tj := (Nat.cast_pos.mpr hj : (0 : ℝ) < ⌊u p⌋₊)
  have tt := (Nat.cast_pos.mpr ht : (0 : ℝ) < chosen p)
  have hw : (1 : ℝ) ≤ number (u p) := by exact_mod_cast ht.trans_le (count_ge ht hj)
  have hd : (digits p : ℝ) = (chosen p : ℝ)^2*(⌊u p⌋₊ : ℝ) := by simp [digits,cap,chosen,u]
  have hh : (chosen p : ℝ)*((chosen p : ℝ)*(4/3)*cutoff (digits p)) ≤ 1/(⌊u p⌋₊ : ℝ) := by
    unfold cutoff
    rw [hd,← div_eq_mul_inv,← mul_div_assoc,div_le_div_iff₀ (by positivity) tj]
    nlinarith [show 0 ≤ (chosen p : ℝ)^2*(⌊u p⌋₊ : ℝ) by positivity]
  have hj' : (chosen p : ℝ)/(2*p) ≤ (chosen p : ℝ)*number (u p) / p := by
    rw [div_le_div_iff₀ (by positivity) hpos]
    nlinarith [mul_nonneg (mul_nonneg tt.le hpos.le) (sub_nonneg.mpr hw), mul_pos tt hpos]
  unfold error
  calc
    _ = (chosen p : ℝ)/(2*p) + (chosen p : ℝ)*((chosen p : ℝ)*(4/3)*cutoff (digits p)) +
        2*((chosen p : ℝ)*number (u p)/p) := by ring
    _ ≤ _ := by linarith

theorem vanishes : Tendsto error atTop (𝓝 0) := by
  have hj : Tendsto (fun p : ℕ => (⌊u p⌋₊ : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp floor_top
  have hsum := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hj).add (ThetaCriticalPrefixDepth.budget.const_mul 3)
  simp only [mul_zero,add_zero] at hsum
  apply squeeze_zero' (Eventually.of_forall fun p => by unfold error cutoff; positivity) _ hsum
  filter_upwards [chosen_top.eventually_gt_atTop 0,floor_top.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℕ)] with p ht hj hp
  exact error_bound ht hj hp

theorem eligible : ∀ᶠ p : ℕ in atTop, chosen p * chosen p ≤ p := by
  filter_upwards [ThetaCriticalPrefixDepth.budget.eventually_lt_const (by norm_num : (0 : ℝ)<1),chosen_top.eventually_gt_atTop 0,
    floor_top.eventually_gt_atTop 0,eventually_gt_atTop (0 : ℕ)] with p h ht hj hp
  have he := (div_lt_iff₀ (Nat.cast_pos.mpr hp : (0 : ℝ)<p)).mp h
  have hraw : chosen p * number (u p) ≤ p := by
    exact_mod_cast (by simpa [u] using he.le : (chosen p : ℝ)*number (u p) ≤ p)
  exact (Nat.mul_le_mul_left _ (count_ge ht hj)).trans hraw

#print axioms vanishes
#print axioms eligible
end Arxiv.«2501.03234».ThetaCriticalGridBudget
