import Green51LogOrderInducedGraphs

/-! # A graph-size threshold in terms of the rarer adjacency probability -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles
namespace Green51InducedSumsetUniversality
open scoped Classical Pointwise

noncomputable def rare_probability (lam : ℝ) := min (1-exp (-lam)) (exp (-lam))

theorem rare_pos {lam : ℝ} (pos : 0<lam) : 0<rare_probability lam := by
  unfold rare_probability
  apply lt_min _ (exp_pos _)
  linarith only [(exp_lt_one_iff.mpr (neg_lt_zero.mpr pos))]

theorem threshold_rate (d s m : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k)) {lam : ℝ} (hl : 0<lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam))
    {θ : ℝ} (tp : 0≤θ) (rate : -θ*log (rare_probability lam)<log 2/4)
    (size : ∀ᶠ k in atTop,(m k:ℝ)≤θ*(d k)) :
    ∃ b c : ℝ,0<b ∧ 0<c ∧ ∀ᶠ k in atTop,
      ((universal_failures (d k) (s k) (m k)).card:ℝ)/((2^(d k)).choose (s k):ℝ)≤
        2*(2:ℝ)^(d k)*exp (-c*exp (b*(d k))) := by
  let u := rare_probability lam
  have pos : 0<u := rare_pos hl
  let h := (log 2/4+θ*log u)/(2*(θ+1))
  have num : 0<log 2/4+θ*log u := by dsimp [u];linarith only [rate]
  have hp : 0<h := div_pos num (by positivity)
  let β := u*exp (-h)
  have bp : 0<β := mul_pos pos (exp_pos _)
  have bu : β<u := by dsimp [β];exact mul_lt_of_lt_one_right pos (exp_lt_one_iff.mpr (by linarith))
  have eq : log β=log u-h := by dsimp [β];rw [log_mul pos.ne' (exp_pos _).ne',log_exp];ring
  have step : 2*(θ+1)*h=log 2/4+θ*log u := by dsimp [h];field_simp
  have fin : -θ*log β<log 2/4 := by rw [eq];nlinarith only [step,hp,mul_nonneg tp hp.le]
  exact logarithmic_rate d s m gd gs room hl.le mass bp (bu.trans_le (min_le_left ..))
    (bu.trans_le (min_le_right ..)) tp fin size

theorem threshold_limit (d s m : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k)) {lam : ℝ} (hl : 0<lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam))
    {θ : ℝ} (tp : 0≤θ) (rate : -θ*log (rare_probability lam)<log 2/4)
    (size : ∀ᶠ k in atTop,(m k:ℝ)≤θ*(d k)) :
    Tendsto (fun k => ((universal_failures (d k) (s k) (m k)).card:ℝ)/
      ((2^(d k)).choose (s k):ℝ)) atTop (𝓝 0) := by
  obtain ⟨b,c,hb,hc,event⟩ := threshold_rate d s m gd gs room hl mass tp rate size
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((superexp_decay hb hc).comp gd)
    (Eventually.of_forall fun k => by positivity) event

theorem balanced (d s m : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k))
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 (log 2)))
    {θ : ℝ} (lo : 0≤θ) (hi : θ<1/4) (size : ∀ᶠ k in atTop,(m k:ℝ)≤θ*(d k)) :
    Tendsto (fun k => ((universal_failures (d k) (s k) (m k)).card:ℝ)/
      ((2^(d k)).choose (s k):ℝ)) atTop (𝓝 0) := by
  have pos : 0<log 2 := log_pos (by norm_num)
  apply threshold_limit d s m gd gs room pos mass lo _ size
  have eq : rare_probability (log 2)=(2:ℝ)⁻¹ := by
    unfold rare_probability;rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2)];norm_num
  rw [eq,log_inv]
  linarith only [mul_lt_mul_of_pos_right hi pos]

end Green51InducedSumsetUniversality

#print axioms Green51InducedSumsetUniversality.rare_probability
#print axioms Green51InducedSumsetUniversality.rare_pos
#print axioms Green51InducedSumsetUniversality.threshold_rate
#print axioms Green51InducedSumsetUniversality.threshold_limit
#print axioms Green51InducedSumsetUniversality.balanced
