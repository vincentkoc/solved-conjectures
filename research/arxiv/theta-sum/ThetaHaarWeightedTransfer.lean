import ThetaHaarUnitLevel

/-! Weighted first-moment transfer for any fixed periodic test. -/
namespace Arxiv.«2501.03234».ThetaHaarWeightedTransfer
open Finset Filter Topology MeasureTheory ThetaProfiniteUnits ThetaPrimeLaw ThetaCharacterPrimeMeans
open ThetaConditionalHaar ThetaIdentityFiber ThetaNaturalPrimeMeans ThetaPeriodMeans
noncomputable section

private theorem expand {q : ℕ} (hq : 0 < q) {g : ℕ → ℝ} (hg : OnMod q g) (n : ℕ) :
    ∑ r∈range q,g r*selectClass r q n=g n := by
  simp [selectClass,mul_ite,Nat.mod_lt n hq,hg n]

private theorem component (hAP : ProgressionMangoldt) {f : ℕ → ℝ} {F : G →₁[haar] ℝ}
    (hF : Represents f F) {q : ℕ} (hq : 0 < q) (r : ℕ) :
    Tendsto (primeMean (fun n => selectClass r q n*f n)) atTop
      (𝓝 (∫ x,(fibre q r).indicator (fun x => F x) x ∂haar)) := by
  obtain ⟨Y,H,E⟩ := masked hF hq r
  rw [←integral_congr_ae E]
  exact prime_mean_lipschitz hAP H LipschitzWith.id

theorem weighted (hAP : ProgressionMangoldt) {f : ℕ → ℝ} {F : G →₁[haar] ℝ}
    (hF : Represents f F) {q : ℕ} (hq : 0 < q) {g : ℕ → ℝ} (hg : OnMod q g) :
    Tendsto (primeMean (fun n => g n*f n)) atTop (𝓝 (∫ x,cylinder q g x*F x ∂haar)) := by
  let A (r : ℕ) := (fibre q r).indicator (fun x => F x)
  have I (r : ℕ) : Integrable (A r) haar := (L1.integrable_coeFn F).indicator (measurable q r)
  have H := tendsto_finsetSum (range q) fun r _ => (component hAP hF hq r).const_mul (g r)
  have Q (x : G) : ∑ r∈range q,g r*A r x=cylinder q g x*F x := by
    have e (r : ℕ) : A r x=cylinder q (selectClass r q) x*F x := by
      rw [←indicator_one]
      by_cases hx : x∈fibre q r <;> simp [A,hx]
    simp_rw [e,←mul_assoc];rw [←sum_mul]
    exact congrArg (·*F x) (expand hq hg _)
  have E : (∑ r∈range q,g r*∫ x,A r x ∂haar)=∫ x,cylinder q g x*F x ∂haar := by
    simp_rw [←integral_const_mul];rw [←integral_finsetSum _ (fun r _ => (I r).const_mul (g r))]
    exact integral_congr_ae (Eventually.of_forall Q)
  rw [←E]
  apply H.congr;intro X
  simp only [primeMean,←mul_div_assoc,←sum_div,Finset.mul_sum]
  rw [sum_comm]
  congr 1;apply sum_congr rfl;intro n _
  simp_rw [←mul_assoc];rw [←sum_mul,expand hq hg]

#print axioms weighted
end
end Arxiv.«2501.03234».ThetaHaarWeightedTransfer
