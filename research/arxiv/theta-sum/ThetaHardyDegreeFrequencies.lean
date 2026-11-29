import ThetaHardyAtomlessDegrees
import ThetaHardyPowerDyadic

/-! Fixed-class prime frequencies for signed Hardy moments at all continuity sets. -/
noncomputable section
open Filter Finset MeasureTheory Set ProbabilityTheory
open scoped Topology NNReal
namespace Arxiv.«2501.03234».ThetaHardyDegreeFrequencies
open ThetaProfiniteUnits ThetaPrimeLaw ThetaHardyPowerPrimeLaw ThetaHardyPowerFunction
open ThetaHardyAtomlessDegrees ThetaShortConditionalLaw ThetaConditionalHaar ThetaShortClassMeans
open ThetaIdentityFiber ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans ThetaDyadicLaw ThetaPrimeDensity ThetaSignedHardyPower

private theorem weighted_test (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) {f : ℕ → ℝ} {F : G →₁[haar] ℝ}
    (hF : Represents f F) {φ : ℝ → ℝ} {K : ℝ≥0} (hp : LipschitzWith K φ) :
    Tendsto (primeMean (fun p => selectClass r q p*φ (f p))) atTop
      (𝓝 (∫ x in fibre q r,φ (F x) ∂haar)) := by
  obtain ⟨Y,hY,hye⟩ := composed hF hp
  obtain ⟨Z,hZ,hze⟩ := masked hY hq r
  have h := prime_mean_lipschitz hAP hZ LipschitzWith.id
  change Tendsto _ atTop (𝓝 (∫ x,Z x ∂haar)) at h
  have he : (∫ x,Z x ∂haar)=∫ x in fibre q r,φ (F x) ∂haar := by
    rw [←integral_indicator (measurable q r)]
    apply integral_congr_ae
    filter_upwards [hye,hze] with x hy hz
    change Z x=(fibre q r).indicator (fun y => φ (F y)) x
    rw [show Z x=(fibre q r).indicator (fun y => Y y) x from hz]
    by_cases hx : x∈fibre q r <;> simp [hx,hy]
  rwa [he] at h

theorem ordinary (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {f : ℕ → ℝ} {F : G →₁[haar] ℝ} (hF : Represents f F) :
    Tendsto (progressionLaw q r f) atTop (𝓝 (law F (positive hAP hq hr hu))) := by
  let μ := law F (positive hAP hq hr hu)
  have hφ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hden := class_prime_density hAP hq hu hr
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro ψ _ ⟨K,hp⟩
  let d := 1/(q.totient:ℝ)
  have hd : 0<d := by dsimp [d];positivity
  have h := weighted_test (r:=r) hAP hq hF hp
  have eq := scaled_integral F (positive hAP hq hr hu) hp.continuous
  rw [mass hAP hq hr hu] at eq
  rw [←eq] at h
  have H := h.div hden hd.ne'
  rw [mul_comm (1/(q.totient:ℝ)),mul_div_cancel_right₀ _ hd.ne'] at H
  apply H.congr'
  filter_upwards [hden.eventually_const_lt hd,class_nonempty hAP hq hu hr] with X hx hne
  simp only [Pi.div_apply]
  rw [prefix_mean,progression_integral hne f hp.continuous.measurable,mul_comm,mul_div_cancel_right₀ _ (ne_of_gt hx)]

def frequency (q r : ℕ) (d : ℝ) (E : Set ℝ) (X : ℕ) : ℝ := by
  classical
  let s := primeSet (fun n => n%q=r) X
  exact (s.filter (fun p => moment p d∈E)).card/(s.card:ℝ)

theorem original (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {d : ℝ} (hd : 0<d) (he : d∉exceptional) {E : Set ℝ} (me : MeasurableSet E) (bd : (frontier E).Countable) :
    Tendsto (frequency q r d E) atTop (𝓝 ((law (markL1 hd) (positive hAP hq hr hu) : Measure ℝ).real E)) := by
  classical
  let ν := law (markL1 hd) (positive hAP hq hr hu)
  let : NullSingletonClass (ν : Measure ℝ) := restricted hd he _
  have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (ordinary hAP hq hr hu (ThetaHardyPowerPrimeLaw.represents hd)) (bd.measure_zero (ν : Measure ℝ))
  apply ((ENNReal.tendsto_toReal (measure_ne_top (ν : Measure ℝ) E)).comp H).congr'
  filter_upwards [class_nonempty hAP hq hu hr] with X hx
  change (progressionLaw q r (fun p => moment p d) X : Measure ℝ).real E=_
  rw [←integral_indicator_one me,progression_integral hx _ (measurable_one.indicator me)]
  simp only [progressionMean,indicator_apply,Pi.one_apply,Finset.sum_boole,frequency]

#print axioms ordinary
#print axioms original
end Arxiv.«2501.03234».ThetaHardyDegreeFrequencies
