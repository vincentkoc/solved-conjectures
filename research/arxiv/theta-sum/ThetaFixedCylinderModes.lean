import ThetaMixedPrimePairing

/-! Averaged mixed coefficients of any fixed mean-zero periodic real test. -/
namespace Arxiv.«2501.03234».ThetaFixedCylinderModes
open Finset Filter Topology Complex DirichletCharacter ThetaPrimitiveSpectrum ThetaLevelCoefficients
open ThetaDirichletRows ThetaNaturalPrimeMeans ThetaVarianceExhaustion ThetaConductorPolynomials
open ThetaConditionalRows ThetaFiniteProjection ThetaPeriodMeans ThetaMixedPrimePairing
open scoped ComplexConjugate
noncomputable section
variable {m : ℕ} [NeZero m]

def moment (g : ℕ → ℝ) (P : Poly) (p : ℕ) : ℂ :=
  ∑ η : DirichletCharacter ℂ m,transform m g η*mode η⁻¹ P p

private theorem finite_limit {ι : Type*} [Fintype ι] (f : ι → ℕ → ℂ) (z c : ι → ℂ)
    (h : ∀ i,Tendsto (primeMeanC (f i)) atTop (𝓝 (z i))) :
    Tendsto (primeMeanC (fun n => ∑ i,c i*f i n)) atTop (𝓝 (∑ i,c i*z i)) := by
  have T := tendsto_finsetSum univ fun i _ => (h i).const_mul (c i)
  apply T.congr;intro X
  simp only [primeMeanC,←mul_div_assoc,←sum_div,mul_sum]
  rw [sum_comm]

theorem coefficient (hAP : ProgressionMangoldt) {g : ℕ → ℝ} (hg : OnMod m g)
    {p : ℕ} [Fact p.Prime] (P : Poly) :
    Tendsto (primeMeanC (fun n => ((p:ℂ)^2*g n)*(centered n:ℂ)*
      conj (model (ThetaPrimeFourierWitness.coefficient (p:=p) P) n))) atTop (𝓝 (moment (m:=m) g P p)) := by
  apply replace_at_primes _ (finite_limit _ _ _ (fun η : DirichletCharacter ℂ m => scaled η⁻¹ hAP P))
  filter_upwards [eventually_gt_atTop m] with n hn hp
  have h := inversion hg (hp.coprime_iff_not_dvd.mpr fun u => hn.not_ge (Nat.le_of_dvd (NeZero.pos m) u))
  rw [←h,model,mul_sum,sum_mul,sum_mul]
  apply sum_congr rfl;intro η _
  rw [show symbol η⁻¹ n=conj (symbol η n) from (MulChar.star_apply' η _).symm];ring

theorem at_one (g : ℕ → ℝ) : transform m g 1=(unitMean m g:ℂ) := by
  simp only [transform,unitMean,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  congr 1;apply sum_congr rfl;intro u _
  rw [MulChar.one_apply u.isUnit,mul_one]

theorem cancels (hAP : ProgressionMangoldt) {g : ℕ → ℝ} (hg : unitMean m g=0) (P : Poly) :
    Tendsto (primeMeanC (moment (m:=m) g P)) atTop (𝓝 0) := by
  have T : ∀ η : DirichletCharacter ℂ m,Tendsto (primeMeanC (fun p => transform m g η*mode η⁻¹ P p)) atTop (𝓝 0) := by
    intro η;by_cases e : η=1
    · subst η;apply tendsto_const_nhds.congr;intro X;simp [at_one,hg,primeMeanC]
    · have L := (ThetaMixedPrimePairing.cancels η⁻¹ hAP (by simpa) P).const_mul (transform m g η)
      rw [mul_zero] at L
      apply L.congr;intro X;simp only [primeMeanC,←mul_div_assoc,mul_sum]
  have H := finite_limit _ (fun _ => (0:ℂ)) (fun _ => (1:ℂ)) T
  unfold moment
  simpa only [mul_zero,sum_const_zero,one_mul] using H

#print axioms coefficient
#print axioms at_one
#print axioms cancels
end
end Arxiv.«2501.03234».ThetaFixedCylinderModes
