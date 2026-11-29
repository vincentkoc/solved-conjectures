import ThetaMovingPrimeProducts
import ThetaAtomEventCylinders

/-! Uniform testing of the scaled moving-prime products against bounded atom-cylinder errors. -/
namespace Arxiv.«2501.03234».ThetaUniformAtomTests
open Filter Topology MeasureTheory Set ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaConductorPolynomials ThetaMovingPrimeProducts ThetaPrimeAmplitudeLimit
open ThetaHaarMixedCovariance ThetaHaarPrimeWitness ThetaHaarPrimeDisplacement ThetaPrimeCoordinateFlip
open ThetaPrimeCoordinateCoupling ThetaAtomEventCylinders
noncomputable section

theorem product_measurable (F : G →₁[haar] ℝ) (P : Poly) (p : ℕ) : Measurable (product F P p) := by
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    have mf := (Lp.stronglyMeasurable F).measurable
    change Measurable (fun x => product F P p x)
    simp only [product,dif_pos hp,productAt,witness,difference,base]
    exact (measurable_const.mul (mf.sub (mf.comp (measurable_const_mul (flip hp))))).mul
      (measurable_const.mul (continuous_cylinder ..).measurable)
  · change Measurable (fun x => product F P p x)
    simp only [product,dif_neg hp];exact measurable_const

theorem first {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {u : Ω → ℝ}
    (m : Measurable u) (I : Integrable (fun x => u x^2) μ) : Integrable u μ := by
  apply ((integrable_const (1:ℝ)).add I).mono' m.aestronglyMeasurable
  apply Eventually.of_forall;intro x;change ‖u x‖ ≤ 1+u x^2
  rw [Real.norm_eq_abs,abs_le];constructor <;> nlinarith only [sq_nonneg (u x+1/2),sq_nonneg (u x-1/2)]

theorem test {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {u e : Ω → ℝ}
    (mu : Measurable u) (me : Measurable e) (eb : ∀ x,|e x| ≤ 1)
    (I : Integrable (fun x => u x^2) μ) {t : ℝ} (ht : 0 < t) :
    |∫ x,e x*u x ∂μ| ≤ t*(∫ x,u x^2 ∂μ)+(∫ x,|e x| ∂μ)/(4*t) := by
  have E : Integrable e μ := (integrable_const (1:ℝ)).mono' me.aestronglyMeasurable (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (eb x))
  have J := (first mu I).bdd_mul me.aestronglyMeasurable (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (eb x))
  apply (abs_integral_le_integral_abs ..).trans
  rw [←integral_const_mul,←integral_div,←integral_add (I.const_mul t) (E.abs.div_const (4*t))]
  apply integral_mono J.abs ((I.const_mul t).add (E.abs.div_const (4*t)));intro x
  change |e x*u x| ≤ t*u x^2+|e x|/(4*t)
  rw [abs_mul,←sub_le_iff_le_add',le_div_iff₀ (show 0 < 4*t by positivity)]
  have h := mul_le_mul_of_nonneg_left (eb x) (abs_nonneg (e x))
  have k := sq_nonneg (2*t*|u x| - |e x|)
  rw [show (2*t*|u x| - |e x|)^2 = 4*t^2*|u x| ^2-4*t*|u x| *|e x| + |e x| *|e x| by ring,sq_abs] at k
  linarith only [k,h]

theorem positive (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F) :
    ∃ P : Poly,∀ᶠ p : ℕ in primes,1 ≤ ∫ x,product F P p x ∂haar := by
  obtain ⟨P,hP⟩ := ThetaPrimeAmplitudeApproximation.original (ε:=1) zero_lt_one
  refine ⟨P,?_⟩
  have H := ThetaPrimeConductorProduct.original.eventually_const_le (show 2 < ThetaPrimeConductorProduct.constant by linarith only [ThetaPrimeProductNumerical.original.1])
  rw [primes,eventually_inf_principal] at H ⊢
  filter_upwards [H,hP,eventually_gt_atTop 2] with p h ha hh hp
  let : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two hh.ne'
  have T := (ThetaHaarPrimeWitness.scaled hAP hF P ho).2
  have K := ThetaScaledLayerStability.cross ho P (by simpa only [one_mul] using @ha this)
  simp only [product,dif_pos hp,productAt];rw [T]
  linarith only [K,h hp]

#print axioms product_measurable
#print axioms test
#print axioms positive
end
end Arxiv.«2501.03234».ThetaUniformAtomTests
