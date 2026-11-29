import ThetaHaarFourierPairing
import ThetaPrimeFourierWitness
import ThetaHaarPrimeDisplacement

/-! The actual signed covariance of the prime-coordinate increment with its bounded Fourier witness. -/
namespace Arxiv.«2501.03234».ThetaHaarPrimeWitness
open Finset Filter Topology Complex MeasureTheory ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaPrimeCoordinateFlip ThetaHaarPrimeDisplacement ThetaHaarFourierPairing
open ThetaPrimeFourierWitness ThetaConductorPolynomials ThetaLevelCoefficients ThetaPrimitiveMomentLower
open ThetaGaussAmplitudePhase ThetaDiagonalConstant
open scoped ComplexConjugate
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def base (P : Poly) := cylinder p (test (ThetaPrimeFourierWitness.coefficient (p:=p) P))
def witness (P : Poly) (x : G) : ℝ := p*base (p:=p) P x

theorem bound (P : Poly) (ho : _root_.Odd p) (x : G) :
    |witness (p:=p) P x| ≤ ThetaAmplitudeGaussModel.size P/Real.pi := by
  let u := ThetaHaarUnitLevel.reduction p x
  have B := ThetaPrimeFourierWitness.bounded P u ((ZMod.isUnit_iff_coprime 2 p).mpr ho.coprime_two_left)
  change |(p:ℝ)*cylinder p (test _) x| ≤ _
  rw [ThetaHaarUnitLevel.cylinder_eq (periodic _)]
  simpa only [test,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] using
    (Complex.abs_re_le_norm ((p:ℂ)*ThetaFiniteProjection.model (ThetaPrimeFourierWitness.coefficient (p:=p) P) (u:ZMod p).val)).trans B

theorem neg (P : Poly) (x : G) : base (p:=p) P (flip (Fact.out (p:=p.Prime))*x)= -base (p:=p) P x := by
  simp only [base,ThetaHaarUnitLevel.cylinder_eq (periodic _),map_mul,ThetaHaarUnitLevel.negative,neg_one_mul,test,
    ThetaPrimeFourierWitness.negative,Complex.neg_re]

theorem reflected {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f z : Ω → ℝ} {t : Ω → Ω} {d M : ℝ} (mp : MeasurePreserving t μ μ)
    (hf : Integrable f μ) (hz : AEStronglyMeasurable z μ) (bd : ∀ᵐ x ∂μ,‖z x‖ ≤ M)
    (neg : ∀ x,z (t x)= -z x)
    (same : (∫ x,z (t x)*(f (t x)-d) ∂μ)=∫ x,z x*(f x-d) ∂μ) :
    Integrable (fun x => (f x-f (t x))*z x) μ ∧
    (∫ x,(f x-f (t x))*z x ∂μ)=2*(∫ x,z x*(f x-d) ∂μ) := by
  let K := fun x => z x*(f x-d)
  have I : Integrable K μ := (hf.sub (integrable_const d)).bdd_mul hz bd
  have J : Integrable (fun x => K (t x)) μ := mp.integrable_comp_of_integrable I
  have eq (x : Ω) : (f x-f (t x))*z x=K x+K (t x) := by simp only [K,neg];ring
  refine ⟨(I.add J).congr (Eventually.of_forall fun x => (eq x).symm),?_⟩
  simp_rw [eq];rw [integral_add I J]
  change (∫ x,K x ∂μ)+(∫ x,K (t x) ∂μ)=2*(∫ x,K x ∂μ)
  change (∫ x,K (t x) ∂μ)=∫ x,K x ∂μ at same
  rw [same,two_mul]

private theorem correlation (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    (P : Poly) (ho : _root_.Odd p) :
    Integrable (fun x => difference F (Fact.out (p:=p.Prime)) x*base (p:=p) P x) haar ∧
    (∫ x,difference F (Fact.out (p:=p.Prime)) x*base (p:=p) P x ∂haar)=
      2*∑ χ∈good p,(value χ*conj (multiplier χ*eval χ P)).re := by
  classical
  let t := flip (Fact.out (p:=p.Prime))
  let Z := base (p:=p) P
  let K := fun x => Z x*(F x-diagonalConstant)
  have meas : Continuous Z := continuous_cylinder ..
  have bd : ∀ᵐ x ∂haar,‖Z x‖ ≤ ThetaAmplitudeGaussModel.size P/Real.pi/(p:ℝ) := by
    apply Eventually.of_forall;intro x;apply (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos p))).mpr
    have H := bound P ho x
    simpa only [witness,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p),Real.norm_eq_abs,mul_comm (p:ℝ)] using H
  have Q := reflected (d:=diagonalConstant) (measurePreserving_mul_left haar t) (L1.integrable_coeFn F)
    meas.aestronglyMeasurable bd (neg P) (integral_mul_left_eq_self K t)
  refine ⟨Q.1,Q.2.trans ?_⟩
  congr 1
  have H := covariance hAP hF (ThetaPrimeFourierWitness.coefficient (p:=p) P)
  change (∫ x,K x ∂haar)=_ at H
  rw [H]
  simp only [ThetaPrimeFourierWitness.coefficient,apply_ite conj, map_zero,mul_ite,mul_zero,apply_ite Complex.re,Complex.zero_re,←sum_filter]
  congr 1;ext;simp

theorem scaled (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    (P : Poly) (ho : _root_.Odd p) :
    Integrable (fun x => ((p:ℝ)*difference F (Fact.out (p:=p.Prime)) x)*witness (p:=p) P x) haar ∧
    (∫ x,((p:ℝ)*difference F (Fact.out (p:=p.Prime)) x)*witness (p:=p) P x ∂haar)=
      2*((p:ℝ)^2*∑ χ∈good p,(value χ*conj (multiplier χ*eval χ P)).re) := by
  have ⟨I,H⟩ := correlation hAP hF P ho
  have e (x : G) : (p*difference F (Fact.out (p:=p.Prime)) x)*witness (p:=p) P x=
      (p:ℝ)^2*(difference F (Fact.out (p:=p.Prime)) x*base (p:=p) P x) := by unfold witness;ring
  simp_rw [e];rw [integral_const_mul,H];exact ⟨I.const_mul _,by ring⟩

#print axioms reflected
#print axioms bound
#print axioms neg
#print axioms scaled
end
end Arxiv.«2501.03234».ThetaHaarPrimeWitness
