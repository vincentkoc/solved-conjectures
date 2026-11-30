import Green51FiniteInducedEmbedding
import Green51SpectralSamplingScale

/-! # Linear-in-dimension induced universality at square-root sample size -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51PoissonCayleyMixing Green51SlicePoissonHistogram
namespace Green51InducedSumsetUniversality
open scoped Classical Pointwise

theorem parameter_rate (d s m : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k)) {lam : ℝ} (hl : 0≤lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam))
    {β γ η θ a : ℝ} (bp : 0<β) (bu : β≤1) (bg : β<γ) (hp : 0<η)
    (lo : γ+η<1-exp (-lam)) (hi : γ+η<exp (-lam))
    (tp : 0≤θ) (ap : 0<a) (small : a<log 2/4) (gap : 0<a+θ*log β)
    (size : ∀ᶠ k in atTop,(m k:ℝ)≤θ*(d k)) :
    ∃ b c : ℝ,0<b ∧ 0<c ∧ ∀ᶠ k in atTop,
      ((universal_failures (d k) (s k) (m k)).card:ℝ)/((2^(d k)).choose (s k):ℝ)≤
        2*(2:ℝ)^(d k)*exp (-c*exp (b*(d k))) := by
  let K := 2*(lam+1)
  have kp : 0<K := by dsimp [K];linarith only [hl]
  have budget := eventual_budget d s mass
  have missing := missing_limit d s gd gs room mass
  have present := (tendsto_const_nhds (f:=atTop) (x:=(1:ℝ))).sub missing
  have right := missing.eventually (lt_mem_nhds hi)
  have left := present.eventually (lt_mem_nhds lo)
  have geo := gd.eventually (geometric_parameters bp bu bg hp tp ap small gap)
  refine ⟨log 2/2-2*a,1/(16*K*(K+1)),by linarith only [small],by positivity,?_⟩
  filter_upwards [right,left,geo,budget,room,size,(tendsto_atTop.mp gd) 2,(tendsto_atTop.mp gs) 2] with k hi' lo' g bud ok count dn sn
  let δ := exp (-a*(d k))
  have parts := g (m k) count
  have cap : δ≤4*K := by
    apply le_trans (b:=1)
    · exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ap.le) (by positivity))
    · dsimp [K];linarith only [hl]
  have start := finite_universal_bound dn sn ok kp (exp_pos _) cap parts.1 bud bp bu hp lo'.le hi'.le parts.2.1 parts.2.2
  have endp := lower_exponent (a:=a) kp (by omega : 0< s k) bud
  apply start.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  simpa only [neg_mul] using neg_le_neg endp

theorem logarithmic_rate (d s m : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k)) {lam : ℝ} (hl : 0≤lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam))
    {β θ : ℝ} (bp : 0<β) (lo : β<1-exp (-lam)) (hi : β<exp (-lam))
    (tp : 0≤θ) (rate : -θ*log β<log 2/4) (size : ∀ᶠ k in atTop,(m k:ℝ)≤θ*(d k)) :
    ∃ b c : ℝ,0<b ∧ 0<c ∧ ∀ᶠ k in atTop,
      ((universal_failures (d k) (s k) (m k)).card:ℝ)/((2^(d k)).choose (s k):ℝ)≤
        2*(2:ℝ)^(d k)*exp (-c*exp (b*(d k))) := by
  obtain ⟨a,ha,small⟩ := exists_between rate
  let u := min (1-exp (-lam)) (exp (-lam))
  have gap : β<u := lt_min lo hi
  let γ := (β+u)/2
  let η := (u-β)/4
  have mid : γ+η<u := by dsimp [γ,η];linarith
  have bu : β≤1 := by linarith only [lo,exp_pos (-lam)]
  have pos : 0≤ -θ*log β := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr tp) (log_nonpos bp.le bu)
  exact parameter_rate d s m gd gs room hl mass bp bu (by dsimp [γ];linarith) (by dsimp [η];linarith)
    (mid.trans_le (min_le_left ..)) (mid.trans_le (min_le_right ..)) tp (pos.trans_lt ha) small
    (by linarith only [ha]) size

theorem original (d s m : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k)) {lam : ℝ} (hl : 0≤lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam))
    {β θ : ℝ} (bp : 0<β) (lo : β<1-exp (-lam)) (hi : β<exp (-lam))
    (tp : 0≤θ) (rate : -θ*log β<log 2/4) (size : ∀ᶠ k in atTop,(m k:ℝ)≤θ*(d k)) :
    Tendsto (fun k => ((universal_failures (d k) (s k) (m k)).card:ℝ)/
      ((2^(d k)).choose (s k):ℝ)) atTop (𝓝 0) := by
  obtain ⟨b,c,hb,hc,event⟩ := logarithmic_rate d s m gd gs room hl mass bp lo hi tp rate size
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((superexp_decay hb hc).comp gd)
    (Eventually.of_forall fun k => by positivity) event

end Green51InducedSumsetUniversality

#print axioms Green51InducedSumsetUniversality.parameter_rate
#print axioms Green51InducedSumsetUniversality.logarithmic_rate
#print axioms Green51InducedSumsetUniversality.original
