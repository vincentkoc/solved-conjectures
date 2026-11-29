import ThetaPrimeCharacterCancellation
import ThetaScaledLayerStability

/-! The mixed signed covariance tends to zero after averaging over the moving prime coordinate. -/
namespace Arxiv.«2501.03234».ThetaMixedGaussCancellation
open Finset Filter Topology Complex DirichletCharacter ThetaPrimitiveSpectrum ThetaConductorPolynomials
open ThetaLevelCoefficients ThetaPrimitiveMomentLower ThetaDirichletRows ThetaMixedAmplitudeLimit
open ThetaCoprimeCharacterTensor ThetaNaturalPrimeMeans ThetaPrimeAmplitudeLimit ThetaTensorArithmeticAmplitude
open scoped ComplexConjugate
noncomputable section
variable {d : ℕ} [NeZero d] (η : DirichletCharacter ℂ d)

def pair {p : ℕ} [Fact p.Prime] (P : Poly) :=
  (p:ℂ)^2*∑ χ∈good p,ThetaLevelCoefficients.value (tensor η χ)*conj (ThetaGaussAmplitudePhase.multiplier χ*eval χ P)

def series (P : Poly) (p : ℕ) := if h : p.Prime then
  let _ : Fact p.Prime := ⟨h⟩
  pair (p:=p) η P
  else 0

theorem formula {p : ℕ} [Fact p.Prime] (hp : _root_.Odd p) (hd : _root_.Odd d) (hc : d.Coprime p)
    (hη : η.IsPrimitive) (ee : η.Even) (P : Poly) :
    pair (p:=p) η P=η⁻¹ (p:ZMod d)*(fixed η*((p:ℂ)/p.totient)/(Real.pi:ℂ)^2*row (p:=p) η P) := by
  have pp : 1 < d*p := (Fact.out (p:=p.Prime)).one_lt.trans_le (Nat.le_mul_of_pos_left _ (NeZero.pos d))
  have nz : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have nt : (p.totient:ℂ)≠0 := Nat.cast_ne_zero.mpr <| (Nat.totient_pos.mpr (NeZero.pos p)).ne'
  have norm (χ : DirichletCharacter ℂ p) (hχ : χ∈good p) :
      ThetaGaussAmplitudePhase.multiplier χ*conj (ThetaGaussAmplitudePhase.multiplier χ)=1/((Real.pi:ℂ)^2*p*(p.totient:ℂ)^2) := by
    rw [mul_conj,←Complex.sq_norm]
    exact_mod_cast ThetaScaledLayerStability.norm_multiplier hp χ hχ
  unfold pair row
  simp only [mul_div_assoc',←mul_assoc,mul_sum]
  rw [sum_div]
  apply sum_congr rfl;intro χ hχ
  rw [signed (hd.mul hp) pp _ (ThetaFixedTwistApproximation.mem hc hη ee χ hχ),separate hc,map_mul]
  have E := norm χ hχ
  linear_combination (norm := (field_simp;ring)) (p:ℂ)^2*η⁻¹ (p:ZMod d)*fixed η*χ⁻¹ (d:ZMod p)*ThetaRamifiedCharacterMean.target (tensor η χ)*conj (eval χ P)*E

theorem original (hAP : ProgressionMangoldt) (hd : _root_.Odd d) (hη : η.IsPrimitive)
    (ee : η.Even) (hne : η≠1) (P : Poly) : Tendsto (primeMeanC (series η P)) atTop (𝓝 0) := by
  obtain ⟨z,H⟩ := ThetaMixedAmplitudeLimit.original η hd hη ee P
  have R := continuous_ofReal.continuousAt.tendsto.comp ThetaPrimeConductorLimit.ratio
  have T := (((R.const_mul (fixed η)).div_const ((Real.pi:ℂ)^2)).mul H)
  have N := ThetaPrimeCharacterCancellation.original hAP (show η⁻¹≠1 by simpa using hne) T
  apply replace_at_primes _ N
  filter_upwards [eventually_gt_atTop d,eventually_gt_atTop 2] with p h₁ h₂
  intro hp
  let : Fact p.Prime := ⟨hp⟩
  have hc := (hp.coprime_iff_not_dvd.mpr fun u => h₁.not_ge (Nat.le_of_dvd (NeZero.pos d) u)).symm
  simp only [series,ThetaMixedAmplitudeLimit.value,dif_pos hp,Function.comp_apply,ofReal_div,ofReal_natCast]
  exact formula η (hp.odd_of_ne_two h₂.ne') hd hc hη ee P

#print axioms formula
#print axioms original
end
end Arxiv.«2501.03234».ThetaMixedGaussCancellation
