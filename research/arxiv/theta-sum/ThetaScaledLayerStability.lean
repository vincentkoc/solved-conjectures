import ThetaGaussAmplitudePhase
import ThetaAmplitudeGaussModel

/-! Quantitative stability of a prime Fourier layer under a fixed polynomial approximation of its complex amplitude. -/
namespace Arxiv.«2501.03234».ThetaScaledLayerStability
open Finset Filter Topology Complex DirichletCharacter ThetaPrimitiveMomentLower ThetaConductorPolynomials
open ThetaGaussAmplitudePhase ThetaPrimeAmplitudeModel ThetaLevelCoefficients ThetaPrimeAmplitudeLimit
open ThetaAllConductorEnergy ThetaConductorLayerLower ThetaSpectralVariance ThetaConductorDecay
open scoped ComplexConjugate
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem layer_mass (q : ℕ) [NeZero q] : ∑ χ∈good q,‖value χ‖^2=energy q := by
  classical
  let e : {χ // χ∈good q} → Mode := fun χ => ⟨q,NeZero.pos _,χ.val,((mem_good _).mp χ.prop).2⟩
  have hi : Function.Injective e := by
    intro χ ψ h;apply Subtype.ext;simpa only [e,Mode.mk.injEq,heq_eq_eq,true_and] using h
  rw [at_level]
  change _=∑ u∈(good q).attach.image e,u.mass
  rw [sum_image hi.injOn,←sum_attach (good q) (fun χ => ‖value χ‖^2)];rfl

theorem norm_multiplier (ho : _root_.Odd p) (χ : DirichletCharacter ℂ p) (hχ : χ∈good p) :
    ‖multiplier χ‖^2=1/(Real.pi^2*p*(p.totient:ℝ)^2) := by
  obtain ⟨_,hpr⟩ := (mem_good _).mp hχ
  have hi : (χ⁻¹).IsPrimitive := (conductor_inv χ).trans hpr
  have two : ‖χ⁻¹ (2:ZMod p)‖=1 := (χ⁻¹).unit_norm_eq_one (ZMod.unitOfCoprime 2 ho.coprime_two_left)
  simp only [multiplier,norm_div,norm_mul,norm_I,two,one_mul,gauss_norm _ hi,norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,norm_natCast,div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  have h : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp

theorem stable (ho : _root_.Odd p) (P : Poly) {ε : ℝ} (he : 0 ≤ ε)
    (hP : 2*(∑ χ∈good p,‖target χ-eval χ P‖^2) ≤ ε*p.totient) :
    (p:ℝ)^2*energy p+(p:ℝ)^2*(∑ χ∈good p,‖multiplier χ*eval χ P‖^2)-ε ≤ 2*((p:ℝ)^2*∑ χ∈good p,(value χ*conj (multiplier χ*eval χ P)).re) := by
  let b (χ : DirichletCharacter ℂ p) := multiplier χ*eval χ P
  have E (χ : DirichletCharacter ℂ p) (hc : χ∈good p) :
      ‖value χ-b χ‖^2=‖target χ-eval χ P‖^2/(Real.pi^2*p*(p.totient:ℝ)^2) := by
    rw [ThetaGaussAmplitudePhase.formula ho χ hc,show b χ=multiplier χ*eval χ P from rfl,
      ←mul_sub,norm_mul,mul_pow,norm_multiplier ho χ hc];ring
  have hp := Fact.out (p:=p.Prime)
  have h₁ : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have h₂ : 0 < (p.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp.pos)
  have h₃ : (p:ℝ) ≤ 2*p.totient := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
    linarith only [hp2]
  have h₄ : (1:ℝ) ≤ Real.pi^2 := by nlinarith only [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  have err : (p:ℝ)^2*(∑ χ∈good p,‖value χ-b χ‖^2) ≤ ε := by
    rw [sum_congr rfl E,←sum_div,←mul_div_assoc,div_le_iff₀ (by positivity)]
    have A := mul_le_mul (show ↑p ≤ 2*(p.totient:ℝ) from h₃) (show 2*(∑ χ∈good p,‖target χ-eval χ P‖^2) ≤ ε*p.totient from hP) (by positivity) (by positivity)
    have B := mul_le_mul_of_nonneg_right h₄ (sq_nonneg (p.totient:ℝ))
    nlinarith only [mul_le_mul_of_nonneg_left A h₁.le,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B he) h₁.le]
  have C : (∑ χ∈good p,‖value χ‖^2)+(∑ χ∈good p,‖b χ‖^2)-(∑ χ∈good p,‖value χ-b χ‖^2) ≤
      2*∑ χ∈good p,(value χ*conj (b χ)).re := by
    rw [←sum_add_distrib,←sum_sub_distrib,mul_sum]
    apply sum_le_sum;intro χ _
    rw [Complex.sq_norm (value χ-b χ),normSq_sub,←Complex.sq_norm,←Complex.sq_norm]
    linarith only [sq_nonneg ‖b χ‖]
  rw [layer_mass] at C
  change (p:ℝ)^2*energy p+(p:ℝ)^2*(∑ χ∈good p,‖b χ‖^2)-ε ≤ _
  linarith only [err,mul_le_mul_of_nonneg_left C (sq_nonneg (p:ℝ))]

theorem cross (ho : _root_.Odd p) (P : Poly)
    (hP : 2*(∑ χ∈good p,‖target χ-eval χ P‖^2) ≤ p.totient) :
    (p:ℝ)^2*energy p-1 ≤ 2*((p:ℝ)^2*∑ χ∈good p,(value χ*conj (multiplier χ*eval χ P)).re) := by
  have H := stable ho P (ε:=1) zero_le_one (by simpa only [one_mul] using hP)
  have hn : 0 ≤ (p:ℝ)^2*∑ χ∈good p,‖multiplier χ*eval χ P‖^2 := by positivity
  linarith only [H,hn]

#print axioms stable
#print axioms layer_mass
#print axioms norm_multiplier
#print axioms cross
end
end Arxiv.«2501.03234».ThetaScaledLayerStability
