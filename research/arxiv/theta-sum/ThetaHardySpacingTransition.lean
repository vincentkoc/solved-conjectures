import ThetaHardySpacingRisk
import ThetaHardySpacingProfiles

/-! Recovery and every critical product transition in the actual limiting class-normalized prime mean square. -/
noncomputable section
open Filter Topology Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardySpacingTransition
open ThetaHardySpacingRisk ThetaHardyDegreeSpacing ThetaHardyResonantWeights ThetaHardyCriticalSpacing
open ThetaHardyResonantProjection ThetaHardyBinomialCutoffs ThetaHardyEndpointRows ThetaHardyEndpointDenominators
open ThetaHardyMellinPrimeEndpoint ThetaHardyBinomialResidual ThetaNaturalPrimeMeans ThetaProfiniteUnits
open ThetaConditionalHaar

lemma mask_sub (q r : ℕ) (X Y : H) : mask q r X-mask q r Y=mask q r (X-Y) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (mask q r X) (mask q r Y),mask_ae q r X,mask_ae q r Y,
    mask_ae q r (X-Y),Lp.coeFn_sub X Y] with x hs hx hy he hd
  rw [hs,he,Pi.sub_apply,hx,hy]
  by_cases m : x∈fibre q r
  · simp only [Set.indicator_of_mem m]
    exact hd.symm
  · simp [m]

lemma mask_limit {ι : Type*} {l : Filter ι} {f : ι → H} {F : H}
    (h : Tendsto f l (𝓝 F)) (q r : ℕ) : Tendsto (fun i => mask q r (f i)) l (𝓝 (mask q r F)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (mask_sub q r (f i) F) ▸ norm_mask q r _) h

lemma phase_risk (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {a : ℝ} (ha : 0<a) {d : ℕ → ℝ} (hd : ∀ k,0<d k) {F : H}
    (L : Tendsto (fun k => spacing k (d k)) atTop (𝓝 a))
    (Y : Tendsto (fun k => predictor k (hd k)) atTop (𝓝 F)) :
    let w : ℝ := q.totient*‖mask q r (endpoint-F)‖^2
    0<w ∧ Tendsto (fun k => risk q r k (d k)) atTop (𝓝 w) := by
  dsimp only
  have Z := (((mask_limit (Y.const_sub endpoint) q r).norm).pow 2).const_mul (q.totient:ℝ)
  have lim : Tendsto (fun k => risk q r k (d k)) atTop (𝓝 (q.totient*‖mask q r (endpoint-F)‖^2)) := by
    apply Z.congr'
    filter_upwards with k
    exact (formula hAP hq hr hu k (hd k)).2.symm
  refine ⟨?_,lim⟩
  obtain ⟨c,hc,B⟩ := ThetaHardySpacingRisk.lower hAP hq hr hu (half_pos ha)
  apply hc.trans_le (ge_of_tendsto lim ?_)
  filter_upwards [eventually_gt_atTop 0,L.eventually_const_lt (half_lt_self ha)] with k hk hs
  exact B hk (hd k) hs.le

theorem critical (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {m : ℕ} (hm : 0< m) {v : ℝ} (hv : 0<v) {d : ℕ → ℝ} (hd : ∀ k,0<d k)
    (L : Tendsto (fun k => ThetaHardyResonantWeights.mass k (d k) (m+1)) atTop (𝓝 v)) :
    let w : ℝ := q.totient*‖mask q r (endpoint-transition m v)‖^2
    0<w ∧ Tendsto (fun k => risk q r k (d k)) atTop (𝓝 w) := by
  have big : 1< m+1 := by omega
  exact phase_risk hAP hq hr hu (one_div_pos.mpr (log_pos (by exact_mod_cast big))) hd
    (spacing_limit big hv L) (resonant hd (ThetaHardyCriticalSpacing.grows big hv L) m hv L)

theorem band (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {d : ℕ → ℝ} (hd : ∀ k,0<d k) {a : ℝ} (ha : 0<a)
    (h : Tendsto (fun k => spacing k (d k)) atTop (𝓝 a)) {M : ℕ} (hm : 0<M)
    (lo : a*log M<1) (hi : 1<a*log (M+1:ℕ)) :
    let w : ℝ := q.totient*‖mask q r (endpoint-ThetaHardyHyperbolicEndpoint.cutoff M)‖^2
    0<w ∧ Tendsto (fun k => risk q r k (d k)) atTop (𝓝 w) :=
  phase_risk hAP hq hr hu ha hd h (ThetaHardySpacingProfiles.band hd h hm lo hi)

theorem all_primes (hAP : ProgressionMangoldt) {ι : Type*} {l : Filter ι} {k : ι → ℕ} {d : ι → ℝ}
    (hk : ∀ i,0<k i) (hd : ∀ i,0<d i) :
    Tendsto (fun i => limUnder atTop (primeMean (fun p => discrepancy (k i) (d i) p^2))) l (𝓝 0) ↔
    Tendsto (fun i => spacing (k i) (d i)) l (𝓝 0) := by
  simpa only [risk,ThetaHardyExtrapolatedPrediction.all_primes] using
    iff_spacing hAP (q:=1) (r:=0) (by decide) (by decide) (by decide) hk hd

#print axioms mask_limit
#print axioms critical
#print axioms band
#print axioms all_primes
end Arxiv.«2501.03234».ThetaHardySpacingTransition
