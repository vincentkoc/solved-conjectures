import ThetaHardyEndpointFourth

/-! The same-prime mean squared error has an exact limit equal to the Haar L² error. -/
noncomputable section
open Finset Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace
namespace Arxiv.«2501.03234».ThetaHardyEndpointPrimeSquares
open ThetaHardyEndpointRows ThetaHardyEndpointIdentification ThetaHardyEndpointFourth
open ThetaHardyEndpointPaired ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans

def cap (k : ℕ) (x : ℝ) := min (x^2) (k:ℝ)
lemma cap_nn (k : ℕ) (x : ℝ) : 0 ≤ cap k x := le_min (sq_nonneg _) (Nat.cast_nonneg _)
lemma cap_cont (k : ℕ) : Continuous (cap k) := by unfold cap;fun_prop

theorem truncated (hAP : ProgressionMangoldt) {f : ℕ → ℝ} {Y : H} (hF : Represents f (asL1 Y)) (k : ℕ) :
    Tendsto (primeMean (fun p => cap k (f p))) atTop (𝓝 (∫ x,cap k (Y x) ∂haar)) := by
  let ψ : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound ⟨cap k,cap_cont k⟩ (2*k) (fun a b => by
    change dist (cap k a) (cap k b) ≤ _
    rw [Real.dist_eq]
    exact (abs_sub ..).trans (by rw [abs_of_nonneg (cap_nn k a),abs_of_nonneg (cap_nn k b)]
                                 unfold cap
                                 linarith only [min_le_right (a^2) (k:ℝ),min_le_right (b^2) (k:ℝ)]))
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (empirical_tendsto hAP hF) ψ
  change Tendsto (fun X => ∫ x,cap k x ∂(empirical f X)) _ (𝓝 (∫ x,cap k x ∂(haarLaw (asL1 Y)))) at h
  rw [haarLaw_integral _ (cap_cont k)] at h
  have e : (∫ x, cap k (asL1 Y x) ∂haar)=∫ x,cap k (Y x) ∂haar := by
    apply integral_congr_ae
    filter_upwards [asL1_ae Y] with x hx
    rw [hx]
  rw [e] at h
  exact h.congr' ((eventually_ge_atTop 2).mono fun X hx => empirical_integral hx f (cap_cont k).measurable)

theorem haar_square (Y : H) : (∫ x,Y x^2 ∂haar)=‖Y‖^2 := by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp [Real.norm_eq_abs,sq_abs]

lemma cap_limit (Y : H) : Tendsto (fun k => ∫ x,cap k (Y x) ∂haar) atTop (𝓝 (‖Y‖^2)) := by
  rw [←haar_square]
  apply tendsto_integral_of_dominated_convergence (fun x => Y x^2)
  · intro k
    exact (cap_cont k).comp_aestronglyMeasurable (Lp.aestronglyMeasurable Y)
  · exact (Lp.memLp Y).integrable_sq
  · intro k
    exact Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (cap_nn k _)];exact min_le_left ..
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (Y x^2))] with k hk
    exact (min_eq_left hk).symm

lemma trunc_error (k : ℕ) (hk : 0 < k) (x : ℝ) : x^2 ≤ cap k x+x^4/k := by
  have pos : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  unfold cap
  by_cases h : x^2 ≤ k
  · rw [min_eq_left h];linarith only [show x^4/k ≥ 0 by positivity]
  · rw [min_eq_right (le_of_not_ge h)]
    have L : x^2 ≤ x^4/k := (le_div_iff₀ pos).mpr (by nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (le_of_not_ge h))])
    linarith

theorem test (hAP : ProgressionMangoldt) {f : ℕ → ℝ} {Y : H} (hF : Represents f (asL1 Y))
    {D : ℝ} (hD : ∀ᶠ X : ℕ in atTop,primeMean (fun p => f p^4) X ≤ D) :
    Tendsto (primeMean (fun p => f p^2)) atTop (𝓝 (‖Y‖^2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have δ : 0 < ε/4 := by linarith
  have Z : Tendsto (fun n : ℕ => D/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨k,hk,hd,h⟩ := ((eventually_ge_atTop 1).and ((Z.eventually_lt_const δ).and (Metric.tendsto_nhds.mp (cap_limit Y) _ δ))).exists
  filter_upwards [hD,Metric.tendsto_nhds.mp (truncated hAP hF k) _ δ] with X hx hh
  have lo := mean_mono (fun p => min_le_left (f p^2) (k:ℝ)) X
  have hi := mean_mono (fun p => trunc_error k hk (f p)) X
  rw [mean_add] at hi
  have div : primeMean (fun p => f p^4/k) X=primeMean (fun p => f p^4) X/k := by
    unfold primeMean
    rw [←sum_div]
    ring
  rw [div] at hi
  have D' := div_le_div_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) k)
  change primeMean (fun p => cap k (f p)) X ≤ _ at lo
  rw [Real.dist_eq,abs_lt] at hh h ⊢
  constructor <;> linarith only [hh.1,hh.2,h.1,h.2,lo,hi,hd,D',he]

theorem original (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0 < d) :
    Tendsto (primeMean (fun p => error d p^2)) atTop (𝓝 (‖gap hd‖^2)) := by
  obtain ⟨_,_,H⟩ := fourth hAP hd
  exact test hAP (ThetaHardyEndpointPaired.represents hd) H

#print axioms truncated
#print axioms test
#print axioms original
end Arxiv.«2501.03234».ThetaHardyEndpointPrimeSquares
