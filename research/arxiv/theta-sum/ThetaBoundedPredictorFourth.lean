import ThetaHardyEndpointFourth

/-! A bounded shift of the theta residual preserves bounded fourth prime moments. -/
noncomputable section
open Filter Topology MeasureTheory Finset
namespace Arxiv.«2501.03234».ThetaBoundedPredictorFourth
open ThetaHardyEndpointFourth ThetaPrimeLaw ThetaCharacterPrimeMeans ThetaNaturalPrimeMeans

theorem original (hAP : ProgressionMangoldt) {v : ℕ → ℝ} {L : ℝ} (pos : 0≤L)
    (bound : ∀ p : ℕ,p.Prime → |v p|≤|residual p|+L) :
    ∃ D : ℝ,0<D ∧ ∀ᶠ X : ℕ in atTop,primeMean (fun p => v p^4) X≤D := by
  let f (x : ℝ) := (|x|+L)^4
  have growth (x : ℝ) : |f x| ≤ (16*(1+L^4))*(1+|x|^4) := by
    rw [abs_of_nonneg (show 0 ≤ f x by dsimp [f]; positivity)]
    by_cases h : L ≤ |x|
    · have e := pow_le_pow_left₀ (add_nonneg (abs_nonneg x) pos) (show |x|+L ≤ 2*|x| by linarith only [h]) 4
      dsimp [f];nlinarith only [e,pow_nonneg pos 4,mul_nonneg (pow_nonneg pos 4) (pow_nonneg (abs_nonneg x) 4)]
    · have e := pow_le_pow_left₀ (add_nonneg (abs_nonneg x) pos) (show |x|+L ≤ 2*L by linarith only [le_of_not_ge h]) 4
      dsimp [f];nlinarith only [e,pow_nonneg (abs_nonneg x) 4,mul_nonneg (pow_nonneg pos 4) (pow_nonneg (abs_nonneg x) 4)]
  obtain ⟨F,hF⟩ := exists_haar_representative hAP residual_approximable
  have h := (ThetaResidualMoments.prime_polynomial_growth hAP hF (φ:=f) (by dsimp [f];fun_prop) growth).2
  let Z := ∫ x,f x ∂(haarLaw F:Measure ℝ)
  refine ⟨|Z|+1,by positivity,?_⟩
  filter_upwards [h.eventually_lt_const (show Z < |Z|+1 by linarith only [le_abs_self Z])] with X hX
  apply (prime_mono (f:=fun p => v p^4) (g:=fun p => f (residual p)) (fun p hp => ?_) X).trans hX.le
  simpa only [Even.pow_abs (by decide : Even 4)] using pow_le_pow_left₀ (abs_nonneg _) (bound p hp) 4


#print axioms original
end Arxiv.«2501.03234».ThetaBoundedPredictorFourth
