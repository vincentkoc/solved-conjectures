import ThetaDiffuseMassInequality
import ThetaPrimeConductorProduct

/-! A lower bound for every finite-set complement in terms of the two arithmetic energy constants. -/
namespace Arxiv.«2501.03234».ThetaQuantitativeDiffuseMass
open Filter Topology MeasureTheory Set ThetaPrimeLaw ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans
open ThetaProfiniteUnits ThetaHaarAtomMarkers ThetaPrimeAmplitudeLimit ThetaPrimeDivisibleMass
open ThetaPrimeConductorProduct ThetaAllConductorEnergy ThetaDiffuseMassInequality ThetaPrimeWitnessEnergy
open ThetaHaarPrimeWitness ThetaMarkedCovariance
noncomputable section

private theorem slack (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    (s : Finset ℝ) {ε a : ℝ} (he : 0 < ε) (ha : 0 < a) (hra : outside F s ≤ a) :
    constant ≤ (a+4*ε)*constantSum+ε+ε/a := by
  obtain ⟨P,hP⟩ := ThetaPrimeAmplitudeApproximation.original he
  have m := ThetaHaarEscapingPrimeMixing.mix hF s (sq_pos_of_pos (cap_pos P)) he
  have D := (((ThetaPrimeDivisibleMass.original.const_mul (a+4*ε)).add_const ε).add_const (ε/a)).add
    ((negligible hAP hF s).const_mul (cap P^2/(4*ε)))
  rw [mul_zero,add_zero] at D
  apply le_of_tendsto_of_tendsto ThetaPrimeConductorProduct.original D
  have top : primes ≤ (atTop : Filter ℕ) := inf_le_left
  have prim : ∀ᶠ p : ℕ in primes,p.Prime := (eventually_principal.mpr fun _ h => h).filter_mono inf_le_right
  filter_upwards [m,prim,hP.filter_mono top,(eventually_gt_atTop 2).filter_mono top] with p hm hp H h₂
  let : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two h₂.ne'
  have mix := hm (squareTest (p:=p) P) (ThetaPrimeWitnessEnergy.periodic P) (fun x => by
    rw [cylinder_value,abs_of_nonneg (sq_nonneg _)]
    have B : |witness (p:=p) P x| ≤ cap P := (ThetaHaarPrimeWitness.bound P ho x).trans (by unfold cap;linarith)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) B 2)
  simp_rw [cylinder_value,indicator] at mix
  exact fixed hAP hF s ho he ha hra he P (@H this) mix

private theorem squeeze (a D K : ℝ) (H : ∀ ε : ℝ,0 < ε → K ≤ (a+4*ε)*D+ε+ε/a) : K ≤ a*D := by
  let e := fun n : ℕ => 1/((n:ℝ)+1)
  have h : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have T := ((((h.const_mul 4).const_add a).mul_const D).add h).add (h.div_const a)
  simp only [mul_zero,add_zero,zero_div] at T
  exact ge_of_tendsto' T (fun n => H (e n) (by dsimp [e];positivity))

theorem finite (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    (s : Finset ℝ) : constant/constantSum ≤ outside F s := by
  let a := outside F s
  let e := fun n : ℕ => 1/((n:ℝ)+1)
  have h : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have T := (h.const_add a).mul_const constantSum
  rw [add_zero] at T
  apply (div_le_iff₀ ThetaPrimeDivisibleMass.positive).mpr
  apply ge_of_tendsto' T
  intro n
  have ep : 0 < e n := by dsimp [e];positivity
  have ha : 0 ≤ a := measureReal_nonneg
  apply squeeze
  intro ε he
  exact slack hAP hF s he (add_pos_of_nonneg_of_pos ha ep) (le_add_of_nonneg_right ep.le)

#print axioms finite
end
end Arxiv.«2501.03234».ThetaQuantitativeDiffuseMass
