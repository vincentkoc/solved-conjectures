import ThetaHaarEventApproximation
import ThetaAtomlessHaarResidual

/-! A positive-measure Haar event cannot annihilate all of the moving prime witnesses. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace Arxiv.«2501.03234».ThetaPositiveEventWitness
open ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans
open ThetaConductorPolynomials ThetaPrimeAmplitudeLimit ThetaMovingPrimeProducts
open ThetaHaarEventApproximation ThetaPeriodMeans ThetaConditionalRows
local instance (T : ℕ) : NeZero T.factorial := ⟨Nat.factorial_ne_zero _⟩

theorem null_of_vanish (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {S : Set G} (hS : MeasurableSet S)
    (vanishes : ∀ P : Poly,Tendsto (fun p => ∫ x,flag S x*product F P p x ∂haar) primes (𝓝 0)) : haar S=0 := by
  classical
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  let m := haar.real S
  by_contra! ne
  have hm : 0 < m := lt_of_le_of_ne measureReal_nonneg (Ne.symm ne)
  obtain ⟨P,pos⟩ := ThetaUniformAtomTests.positive hAP hF
  obtain ⟨B,hB,bd⟩ := ThetaMovingPrimeProducts.bounded hAP hF P
  obtain ⟨δ,hd,modulus⟩ := ThetaAtomDepartureTest.modulus hB (show 0 < m/8 by positivity)
  obtain ⟨T,g,period,gb,approx⟩ := ThetaHaarEventApproximation.approximate hS (lt_min hd (show 0 < m/8 by positivity))
  let C := cylinder T g
  let A := flag S
  let σ := ∫ x,C x ∂haar
  let b := fun n => g n-σ
  have ic : Integrable C haar := (continuous_cylinder ..).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ia := ThetaHaarEventApproximation.integrable hS
  have clos : m-σ ≤ m/8 := by
    calc _ = ∫ x,A x-C x ∂haar := by rw [integral_sub ia ic];exact congrArg (fun y => y-σ) (show (∫ x,A x ∂haar)=m from integral_indicator_one hS).symm
         _ ≤ |∫ x,A x-C x ∂haar| := le_abs_self _
         _ ≤ _ := (abs_integral_le_integral_abs ..).trans (approx.trans (min_le_right ..))
  have z : unitMean T.factorial b=0 := by
    rw [←integral_cylinder];change (∫ x,C x-σ ∂haar)=0;rw [integral_sub ic (integrable_const σ)];simp [σ]
  have Z := ThetaMovingPrimeProducts.mean_zero hAP hF (g:=b) (fun n => by simp only [b,period n]) z P
  have small := (vanishes P).eventually_le_const (show 0 < m/8 by positivity)
  suffices 0 ≤ -(m/2) by linarith
  apply ThetaAtomlessHaarResidual.prime_lower _ Z
  filter_upwards [bd,pos,small] with p h H J
  let U := product F P p
  have mu := ThetaUniformAtomTests.product_measurable F P p
  have I : Integrable U haar := ThetaUniformAtomTests.first mu h.1
  have ma : Measurable A := ThetaHaarEventApproximation.measurable hS
  have mc : Measurable C := (continuous_cylinder ..).measurable
  have av (x : G) : 0 ≤ A x ∧ A x ≤ 1 := bounds S x
  have cv (x : G) : 0 ≤ C x ∧ C x ≤ 1 := gb _
  have cb (x : G) : |C x-A x| ≤ 1 := by rw [abs_le];constructor <;> linarith only [(av x).1,(av x).2,(cv x).1,(cv x).2]
  have D := modulus U (fun x => C x-A x) mu (mc.sub ma) cb h.1 h.2 (by
    simp_rw [abs_sub_comm (C _)];exact approx.trans (min_le_left ..))
  have ai := I.bdd_mul ma.aestronglyMeasurable (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (av x).1).le.trans (av x).2))
  have ci := I.bdd_mul mc.aestronglyMeasurable (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (cv x).1).le.trans (cv x).2))
  change (∫ x,A x*U x ∂haar) ≤ m/8 at J
  simp_rw [sub_mul] at D
  rw [integral_sub ci ai] at D
  change (∫ x,(C x-σ)*U x ∂haar) ≤ -(m/2)
  simp_rw [sub_mul];rw [integral_sub ci (I.const_mul σ),integral_const_mul]
  have σ₀ : 0 ≤ σ := by linarith
  linarith only [(abs_le.mp D).2,J,clos,mul_le_mul_of_nonneg_left H σ₀,hm]

#print axioms null_of_vanish
end Arxiv.«2501.03234».ThetaPositiveEventWitness
