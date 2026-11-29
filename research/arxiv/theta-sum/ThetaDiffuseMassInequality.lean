import ThetaMarkedCovariance
import ThetaHaarEscapingPrimeMixing
import ThetaPrimeWitnessEnergy
import ThetaScaledLayerStability

/-! Cancellation of the approximating polynomial energy in the atom-mass inequality. -/
namespace Arxiv.«2501.03234».ThetaDiffuseMassInequality
open Finset Filter Topology MeasureTheory Set ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaPrimeCoordinateFlip ThetaHaarPrimeDisplacement ThetaPrimeCoordinateCoupling
open ThetaConductorPolynomials ThetaPrimeAmplitudeLimit ThetaPrimeDivisibleMass ThetaAllConductorEnergy
open ThetaPrimitiveMomentLower ThetaPrimeAmplitudeModel ThetaHaarAtomMarkers ThetaPrimeWitnessEnergy
open ThetaHaarPrimeWitness ThetaMarkedCovariance
noncomputable section

def outside (F : G →₁[haar] ℝ) (s : Finset ℝ) := (haarLaw F : Measure ℝ).real (s : Set ℝ)ᶜ

theorem indicator (F : G →₁[haar] ℝ) (s : Finset ℝ) : (∫ x,marker F s x ∂haar)=outside F s := by
  have mf := (Lp.stronglyMeasurable F).measurable
  have hs : MeasurableSet {x : G | F x∉s} := (mf s.measurableSet).compl
  calc _ = haar.real {x : G | F x∉s} := integral_indicator_one hs
       _ = _ := ?_
  change _=((Measure.map (fun x => F x) haar) (s:Set ℝ)ᶜ).toReal
  rw [Measure.map_apply mf s.measurableSet.compl];rfl

def cap (P : Poly) := ThetaAmplitudeGaussModel.size P/Real.pi+1

theorem cap_pos (P : Poly) : 0 < cap P := by
  have hs : 0 ≤ ThetaAmplitudeGaussModel.size P := sum_nonneg fun _ _ => norm_nonneg _
  unfold cap;positivity

theorem fixed (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    (s : Finset ℝ) {p : ℕ} [Fact p.Prime] (ho : _root_.Odd p) {ε a t : ℝ}
    (he : 0 < ε) (ha : 0 < a) (hra : outside F s ≤ a) (ht : 0 < t)
    (P : Poly) (approx : 2*(∑ χ∈good p,‖target χ-eval χ P‖^2) ≤ ε*p.totient)
    (mix : |(∫ x,marker F s x*witness (p:=p) P x^2 ∂haar)-outside F s*(∫ x,witness (p:=p) P x^2 ∂haar)| ≤ ε) :
    (p:ℝ)^2*energy p ≤ (a+4*t)*((p:ℝ)^2*multipleMass p)+ε+ε/a+
      (cap P^2/(4*t))*haar.real (departure F s p) := by
  let hp : p.Prime := Fact.out
  let W (x : G) := (p:ℝ)*difference F hp x
  let Z := witness (p:=p) P
  have bd (x : G) : |Z x| ≤ cap P := (ThetaHaarPrimeWitness.bound P ho x).trans (by unfold cap;linarith)
  have Z₂ (x : G) : ‖Z x^2‖ ≤ cap P^2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bd x) 2
  have q : Integrable (marker F s) haar := (integrable_const (1:ℝ)).indicator (((Lp.stronglyMeasurable F).measurable s.measurableSet).compl)
  have J : Integrable (fun x => marker F s x*Z x^2) haar := q.mul_bdd
    ((continuous_cylinder p (squareTest (p:=p) P)).aestronglyMeasurable) (Eventually.of_forall Z₂)
  have ⟨I,H⟩ := ThetaHaarPrimeWitness.scaled hAP hF P ho
  have ⟨I₂,H₂⟩ := ThetaHaarPrimeDisplacement.bound hAP hF hp
  have exp (x : G) : W x^2=(p:ℝ)^2*difference F hp x^2 := mul_pow ..
  have IW : Integrable (fun x => W x^2) haar := by simp_rw [exp];exact I₂.const_mul _
  have U : (∫ x,W x^2 ∂haar) ≤ 4*((p:ℝ)^2*multipleMass p) := by
    simp_rw [exp];rw [integral_const_mul]
    linarith only [mul_le_mul_of_nonneg_left H₂ (sq_nonneg (p:ℝ))]
  have eq (x : G) : W x=(p:ℝ)*(F x-moved F p x) := by simp [W,difference,moved,translation,dif_pos hp]
  have T := ThetaMarkedCovariance.split s p ha ht eq bd I IW J
  have E := ThetaScaledLayerStability.stable ho P he.le approx
  change (p:ℝ)^2*energy p+cost (p:=p) P-ε ≤ _ at E
  change (∫ x,W x*Z x ∂haar)=_ at H
  rw [←H] at E
  have ZB := ThetaPrimeWitnessEnergy.bound (p:=p) hAP P
  have lz : 0 ≤ ∫ x,Z x^2 ∂haar := integral_nonneg fun _ => sq_nonneg _
  have V := (le_abs_self _).trans mix
  have Q : (∫ x,marker F s x*Z x^2 ∂haar)/a ≤ cost (p:=p) P+ε/a := by
    apply (div_le_iff₀ ha).mpr
    rw [add_mul,div_mul_cancel₀ _ ha.ne']
    linarith only [V,mul_le_mul_of_nonneg_right hra lz,mul_le_mul_of_nonneg_left ZB ha.le]
  linarith only [E,T,Q,mul_le_mul_of_nonneg_left U (show 0 ≤ a/4+t by positivity)]

#print axioms indicator
#print axioms fixed
end
end Arxiv.«2501.03234».ThetaDiffuseMassInequality
