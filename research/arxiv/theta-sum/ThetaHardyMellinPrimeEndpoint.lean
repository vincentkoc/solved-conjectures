import ThetaHardyMellinRate
import ThetaShortClassMeans

/-! The O(d²) same-prime mean square error persists in every fixed reduced progression. -/
noncomputable section
open Filter Topology MeasureTheory Real Set
namespace Arxiv.«2501.03234».ThetaHardyMellinPrimeEndpoint
open ThetaHardyEndpointRows ThetaHardyEndpointDenominators ThetaHardyEndpointWeights
open ThetaHardyEndpointIdentification ThetaHardyEndpointPaired ThetaHardyEndpointFourth
open ThetaPrimeLaw ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans ThetaDyadicLaw
open ThetaConditionalHaar ThetaIdentityFiber ThetaShortClassMeans ThetaPrimeDensity ThetaProfiniteUnits

def mask (q a : ℕ) (Y : H) : H := ((Lp.memLp Y).indicator (measurable q a)).toLp _
lemma mask_ae (q a : ℕ) (Y : H) : (fun x => mask q a Y x)=ᵐ[haar](fibre q a).indicator Y := MemLp.coeFn_toLp _
lemma norm_mask (q a : ℕ) (Y : H) : ‖mask q a Y‖ ≤ ‖Y‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [mask_ae q a Y] with x hx
  rw [hx]
  by_cases h : x∈fibre q a <;> simp [h]

lemma selected {q a : ℕ} (hq : 0 < q) {d : ℝ} (hd : 0 < d) :
    Represents (fun p => selectClass a q p*error d p) (asL1 (mask q a (gap hd))) := by
  obtain ⟨F,hF,hY⟩ := masked (ThetaHardyEndpointPaired.represents hd) hq a
  have eq : F=asL1 (mask q a (gap hd)) := by
    apply Lp.ext
    filter_upwards [hY,asL1_ae (gap hd),asL1_ae (mask q a (gap hd)),mask_ae q a (gap hd)] with x he hs ht hm
    rw [he,ht,hm]
    by_cases h : x∈fibre q a <;> simp [h,hs]
  rwa [←eq]

theorem class_limit (hAP : ProgressionMangoldt) {q a : ℕ} (hq : 0 < q) (ha : a < q) (hu : a.Coprime q)
    {d : ℝ} (hd : 0 < d) : Tendsto (progressionMean q a (fun p => error d p^2)) atTop
        (𝓝 (q.totient*‖mask q a (gap hd)‖^2)) := by
  obtain ⟨D,_,hD⟩ := fourth hAP hd
  let f := fun p => selectClass a q p*error d p
  have fourth_bound : ∀ᶠ X : ℕ in atTop,primeMean (fun p => f p^4) X ≤ D := by
    filter_upwards [hD] with X hx
    apply (mean_mono (fun p => ?_) X).trans hx
    unfold f selectClass
    split_ifs <;> simp [show 0 ≤ error d p^4 by positivity]
  have T := ThetaHardyEndpointPrimeSquares.test hAP (selected (a:=a) hq hd) fourth_bound
  have e (p : ℕ) : f p^2=selectClass a q p*error d p^2 := by
    unfold f selectClass
    split_ifs <;>simp
  change Tendsto (primeMean (fun p => f p^2)) _ _ at T
  simp_rw [e] at T
  have H := class_prime_density hAP hq hu ha
  have pos : 0 < 1/(q.totient:ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq))
  have V := T.div H pos.ne'
  rw [show ‖mask q a (gap hd)‖^2/(1/(q.totient:ℝ))=q.totient*‖mask q a (gap hd)‖^2 by simp [div_eq_mul_inv,mul_comm]] at V
  apply V.congr'
  filter_upwards [H.eventually_const_lt pos] with X hx
  change primeMean _ X/_=_
  rw [prefix_mean,mul_div_cancel_left₀ _ (ne_of_gt hx)]

theorem paired (hAP : ProgressionMangoldt) : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℝ), 0 < d →
    (∃ V : ℝ, 0 ≤ V ∧ V ≤ C*d^2 ∧ Tendsto (primeMean (fun p => error d p^2)) atTop (𝓝 V)) ∧
      ∀ {q a : ℕ}, 0 < q → a < q → a.Coprime q →
        ∃ V : ℝ, 0 ≤ V ∧ V ≤ q.totient*(C*d^2) ∧
          Tendsto (progressionMean q a (fun p => error d p^2)) atTop (𝓝 V) := by
  obtain ⟨K,hK,HK⟩ := ThetaHardyMellinRate.linear
  refine ⟨K^2,sq_pos_of_pos hK,fun d hd => ?_⟩
  have S := pow_le_pow_left₀ (norm_nonneg _) (HK d hd) 2
  rw [mul_pow] at S
  refine ⟨⟨_,sq_nonneg _,S,ThetaHardyEndpointPrimeSquares.original hAP hd⟩,?_⟩
  intro q a hq ha hu
  exact ⟨_,mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _),
    mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (norm_mask q a _) 2).trans S) (Nat.cast_nonneg _),
    class_limit hAP hq ha hu hd⟩

#print axioms class_limit
#print axioms paired
end Arxiv.«2501.03234».ThetaHardyMellinPrimeEndpoint
