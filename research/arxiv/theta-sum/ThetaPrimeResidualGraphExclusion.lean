import ThetaPositiveEventWitness
import ThetaPrimeFlipGraphTest
import ThetaSmoothPrimePredictors

/-! The Haar residual agrees with any prime-flip-smooth measurable predictor only on a null set. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace Arxiv.«2501.03234».ThetaPrimeResidualGraphExclusion
open ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans
open ThetaPrimeAmplitudeLimit ThetaPrimeCoordinateCoupling ThetaPrimeCoordinateFlip
open ThetaMovingPrimeProducts ThetaConductorPolynomials ThetaHaarPrimeWitness ThetaDiffuseMassInequality

theorem original (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {g : G → ℝ} (mg : Measurable g) (hg : ThetaSmoothPrimePredictors.negligible g) (a : ℝ) :
    haar {x : G | F x-g x=a}=0 := by
  let S := {x : G | F x-g x=a}
  have mS : MeasurableSet S := measurableSet_eq_fun ((Lp.stronglyMeasurable F).measurable.sub mg) measurable_const
  apply ThetaPositiveEventWitness.null_of_vanish hAP hF mS
  intro P
  apply ThetaPrimeFlipGraphTest.vanish hAP hF P mS
  intro ε he
  have c := cap_pos P
  rw [primes,eventually_inf_principal]
  filter_upwards [hg _ (div_pos he c),eventually_gt_atTop 2] with p H hp pr
  let _ : Fact p.Prime := ⟨pr⟩
  intro x hx ht
  change F x-g x=a at hx
  change F (translation p*x)-g (translation p*x)=a at ht
  simp only [translation,dif_pos pr] at ht
  have eq : F x-F (flip pr*x)=g x-g (flip pr*x) := by linarith only [hx,ht]
  change |product F P p x|≤ε
  simp only [product,dif_pos pr,ThetaHaarMixedCovariance.productAt,ThetaHaarPrimeDisplacement.difference,eq,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p)]
  have v := H pr x
  rw [Real.dist_eq,abs_sub_comm] at v
  have W : |witness (p:=p) P x|≤cap P := (ThetaHaarPrimeWitness.bound P (pr.odd_of_ne_two hp.ne') x).trans
    (by unfold cap;linarith)
  exact (mul_le_mul_of_nonneg_left W (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))).trans ((le_div_iff₀ c).mp v)

theorem law (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {g : G → ℝ} (mg : Measurable g) (hg : ThetaSmoothPrimePredictors.negligible g) :
    NullSingletonClass (Measure.map (fun x : G => F x-g x) haar) := by
  constructor
  intro a
  have m : Measurable (fun x : G => F x-g x) := (Lp.stronglyMeasurable F).measurable.sub mg
  rw [Measure.map_apply m (measurableSet_singleton a)]
  exact original hAP hF mg hg a

#print axioms original
#print axioms law
end Arxiv.«2501.03234».ThetaPrimeResidualGraphExclusion
