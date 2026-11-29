import Erdos478ForecastBandProducts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Integer power cutoffs for menus of polynomial size -/

namespace Erdos478.CollisionPatterns
open Filter Topology Real
noncomputable section

def listCut (β : ℝ) (J : ℕ) : ℕ := ⌊(J:ℝ)^β⌋₊

theorem listCut_growth {β : ℝ} (hp : 0<β) : Tendsto (listCut β) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)

theorem listCut_le {β : ℝ} (h : β≤1) : ∀ᶠ J : ℕ in atTop, listCut β J≤J := by
  filter_upwards [eventually_ge_atTop 1] with J hJ
  apply Nat.floor_le_of_le
  simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by exact_mod_cast hJ : (1:ℝ)≤J) h

theorem log_listCut {β : ℝ} (hp : 0<β) :
    Tendsto (fun J : ℕ => log (listCut β J)/log J) atTop (𝓝 β) := by
  have grow := (tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have r : Tendsto (fun J : ℕ => (listCut β J:ℝ)/(J:ℝ)^β) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp grow
  have num := (continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp r
  rw [log_one] at num
  have res := (num.div_atTop (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).add_const β
  rw [zero_add] at res
  apply res.congr'
  filter_upwards [(listCut_growth hp).eventually_gt_atTop 0,eventually_ge_atTop 2] with J c j
  have p : 1<(J:ℝ) := by exact_mod_cast (show 1<J by omega)
  change log ((listCut β J:ℝ)/(J:ℝ)^β)/log J+β=_
  rw [log_div (by exact_mod_cast c.ne') (rpow_pos_of_pos (zero_lt_one.trans p) _).ne',
    log_rpow (zero_lt_one.trans p)]
  field_simp [(log_pos p).ne']
  ring

theorem list_cut_fee {α β : ℝ} (hp : 0<β) (hlt : α<β) {L : ℕ → ℕ}
    (size : ∀ᶠ J : ℕ in atTop, (L J:ℝ)≤(J:ℝ)^α) :
    Tendsto (fun J : ℕ => (L J:ℝ)/(listCut β J:ℝ)) atTop (𝓝 0) := by
  have grow := (tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have r : Tendsto (fun J : ℕ => (listCut β J:ℝ)/(J:ℝ)^β) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp grow
  have van := (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have res := van.div r one_ne_zero
  rw [zero_div] at res
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds res
  · exact Eventually.of_forall (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [size,eventually_gt_atTop 0] with J h hJ
    have p : 0<(J:ℝ) := by exact_mod_cast hJ
    change _≤(J:ℝ)^(-(β-α))/((listCut β J:ℝ)/(J:ℝ)^β)
    rw [neg_sub,rpow_sub p,div_div_div_cancel_right₀ (rpow_pos_of_pos p β).ne']
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

#print axioms listCut_growth
#print axioms listCut_le
#print axioms log_listCut
#print axioms list_cut_fee
end
end Erdos478.CollisionPatterns
