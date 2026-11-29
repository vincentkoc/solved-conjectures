import Erdos478ForecastListCutoffs

/-! # Polynomial list sizes on nested factorial-gap bands -/

namespace Erdos478.CollisionPatterns
open Filter Topology Real
noncomputable section

def belowExponent (b L : ℕ → ℕ) (q : ℝ) : Prop :=
  ∃ τ : ℝ, 0≤τ ∧ τ<q ∧ ∀ᶠ n : ℕ in atTop, (L n:ℝ)≤(b n:ℝ)^τ

theorem cut_dominates {t β : ℝ} (hp : 0<β) (hlt : t<β) :
    ∀ᶠ J : ℕ in atTop, (J:ℝ)^t≤(listCut β J:ℝ) := by
  filter_upwards [(log_listCut hp).eventually_const_lt hlt,
    (listCut_growth hp).eventually_gt_atTop 0,eventually_ge_atTop 2] with J h hc hJ
  have p : 1<(J:ℝ) := by exact_mod_cast (show 1<J by omega)
  have pos : 0<(listCut β J:ℝ) := by exact_mod_cast hc
  have low := (lt_div_iff₀ (log_pos p)).mp h
  rw [rpow_def_of_pos (zero_lt_one.trans p),← exp_log pos]
  apply exp_le_exp.mpr
  linarith

theorem smaller_budget {b L : ℕ → ℕ} (hb : Tendsto b atTop atTop)
    {β q : ℝ} (hp : 0<β) (size : belowExponent b L (β*q)) :
    belowExponent (fun n => listCut β (b n)) L q := by
  obtain ⟨τ,non,lt,h⟩ := size
  have less : τ/β<q := (div_lt_iff₀ hp).mpr (by linarith)
  obtain ⟨u,lo,hi⟩ := exists_between less
  have up := (div_nonneg non hp.le).trans_lt lo
  have s : τ/u<β := (div_lt_iff₀ up).mpr (by linarith only [(div_lt_iff₀ hp).mp lo])
  refine ⟨u,up.le,hi,?_⟩
  filter_upwards [h,hb.eventually (cut_dominates hp s)] with n hn cut
  apply hn.trans
  have rise := rpow_le_rpow (by positivity : 0≤(b n:ℝ)^(τ/u)) cut up.le
  rwa [← rpow_mul (Nat.cast_nonneg _),div_mul_cancel₀ _ up.ne'] at rise

theorem budget_fee {b L : ℕ → ℕ} (hb : Tendsto b atTop atTop)
    {β : ℝ} (hp : 0<β) (size : belowExponent b L β) :
    Tendsto (fun n => (L n:ℝ)/(listCut β (b n):ℝ)) atTop (𝓝 0) := by
  obtain ⟨τ,_,lt,h⟩ := size
  have bound (J : ℕ) : (listCut τ J:ℝ)≤(J:ℝ)^τ := Nat.floor_le (by positivity)
  have lim := (list_cut_fee hp lt (Eventually.of_forall bound)).comp hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · exact Eventually.of_forall (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [h] with n hn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Nat.le_floor hn

#print axioms cut_dominates
#print axioms smaller_budget
#print axioms budget_fee
end
end Erdos478.CollisionPatterns
