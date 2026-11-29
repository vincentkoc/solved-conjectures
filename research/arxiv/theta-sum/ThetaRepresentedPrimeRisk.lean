import ThetaHardyMellinPrimeEndpoint

/-! Transfer the mean square of a represented statistic to each fixed prime class under a fourth moment bound. -/
noncomputable section
open Filter Topology MeasureTheory Set
namespace Arxiv.«2501.03234».ThetaRepresentedPrimeRisk
open ThetaHardyEndpointRows ThetaHardyEndpointIdentification ThetaHardyMellinPrimeEndpoint
open ThetaPrimeLaw ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans ThetaDyadicLaw
open ThetaConditionalHaar ThetaIdentityFiber ThetaShortClassMeans ThetaPrimeDensity ThetaProfiniteUnits

lemma selected {q a : ℕ} (hq : 0<q) {f : ℕ → ℝ} {Y : H} (rep : Represents f (asL1 Y)) :
    Represents (fun p => selectClass a q p*f p) (asL1 (mask q a Y)) := by
  obtain ⟨F,hF,hY⟩ := masked rep hq a
  have eq : F=asL1 (mask q a Y) := by
    apply Lp.ext
    filter_upwards [hY,asL1_ae Y,asL1_ae (mask q a Y),mask_ae q a Y] with x he hs ht hm
    rw [he,ht,hm]
    by_cases h : x∈fibre q a <;> simp [h,hs]
  rwa [←eq]

theorem limit (hAP : ProgressionMangoldt) {q a : ℕ} (hq : 0<q) (ha : a<q) (hu : a.Coprime q)
    {v : ℕ → ℝ} {Y : H} (rep : Represents v (asL1 Y)) {D : ℝ}
    (hD : ∀ᶠ X : ℕ in atTop,primeMean (fun p => v p^4) X≤D) :
    Tendsto (progressionMean q a (fun p => v p^2)) atTop (𝓝 (q.totient*‖mask q a Y‖^2)) := by
  let f := fun p => selectClass a q p*v p
  have fourth_bound : ∀ᶠ X : ℕ in atTop,primeMean (fun p => f p^4) X ≤ D := by
    filter_upwards [hD] with X hx
    apply (mean_mono (fun p => ?_) X).trans hx
    unfold f selectClass
    split_ifs <;> simp [show 0 ≤ v p^4 by positivity]
  have T := ThetaHardyEndpointPrimeSquares.test hAP (selected (a:=a) hq rep) fourth_bound
  have e (p : ℕ) : f p^2=selectClass a q p*v p^2 := by
    unfold f selectClass
    split_ifs <;>simp
  change Tendsto (primeMean (fun p => f p^2)) _ _ at T
  simp_rw [e] at T
  have H := class_prime_density hAP hq hu ha
  have pos : 0 < 1/(q.totient:ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq))
  have V := T.div H pos.ne'
  rw [show ‖mask q a Y‖^2/(1/(q.totient:ℝ))=q.totient*‖mask q a Y‖^2 by simp [div_eq_mul_inv,mul_comm]] at V
  apply V.congr'
  filter_upwards [H.eventually_const_lt pos] with X hx
  change primeMean _ X/_=_
  rw [prefix_mean,mul_div_cancel_left₀ _ (ne_of_gt hx)]


#print axioms limit
end Arxiv.«2501.03234».ThetaRepresentedPrimeRisk
