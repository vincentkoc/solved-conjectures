import ThetaPrimeAmplitudeLimit
import ThetaAllConductorEnergy

/-! A positive limit for the exact prime-conductor layers of the original theta variance. -/
namespace Arxiv.«2501.03234».ThetaPrimeConductorLimit
open Finset Filter Topology Real Complex DirichletCharacter ThetaConductorDecay ThetaPrimitiveMomentLower
open ThetaSpectralVariance ThetaConductorLayerLower ThetaPrimeAmplitudeModel ThetaPrimeAmplitudeLimit
open ThetaAllConductorEnergy ThetaPrimeCharacterRMS
noncomputable section

private theorem two (p : ℕ) [Fact p.Prime] (ho : _root_.Odd p) (χ : DirichletCharacter ℂ p) :
    ‖(2:ℂ)-χ 2‖^2=5-4*(χ 2).re := by
  have u : ‖χ 2‖=1 := χ.unit_norm_eq_one (ZMod.unitOfCoprime 2 ho.coprime_two_left)
  have hz : normSq (χ 2)=1 := by rw [←Complex.sq_norm,u];norm_num
  rw [Complex.sq_norm,normSq_sub,hz]
  norm_num [Complex.normSq_apply,Complex.mul_re]
  ring

private theorem each {p : ℕ} [Fact p.Prime] (ho : _root_.Odd p) (χ : DirichletCharacter ℂ p) (hc : χ∈good p) :
    ‖ThetaLevelCoefficients.value χ‖^2=‖target χ‖^2/(π^2*p*(p.totient:ℝ)^2) := by
  obtain ⟨hod,hpr⟩ := (mem_good _).mp hc
  rw [primitive_value χ hpr (ThetaOddCharacterMean.ne_one hod) ho,
    odd_magnitude χ hpr ho (Fact.out (p:=p.Prime)).one_lt hod]
  simp only [target,norm_mul,norm_pow,two p ho χ,div_pow,mul_pow,sq_sqrt (Nat.cast_nonneg p)]
  ring

theorem exact_prime {p : ℕ} [Fact p.Prime] (ho : _root_.Odd p) :
    (p:ℝ)^2*energy p=((p:ℝ)/p.totient)*(magnitude p)^2/(2*π^2) := by
  classical
  let e : {χ // χ∈good p} → Mode := fun χ => ⟨p,NeZero.pos _,χ.val,((mem_good _).mp χ.prop).2⟩
  have hi : Function.Injective e := by
    intro χ ψ h;apply Subtype.ext;simpa only [e,Mode.mk.injEq,heq_eq_eq,true_and] using h
  have H : energy p=(∑ χ∈good p,‖target χ‖^2)/(π^2*p*(p.totient:ℝ)^2) := by
    rw [at_level]
    change (∑ u∈(good p).attach.image e,u.mass)=_
    rw [sum_image hi.injOn,←sum_attach (good p) (fun χ => ‖target χ‖^2),sum_div]
    exact sum_congr rfl (fun χ _ => each ho χ.val χ.prop)
  rw [H,ThetaPrimeAmplitudeLimit.value,ThetaPrimeCharacterRMS.square]
  have hq := Nat.cast_pos (α:=ℝ).mpr (Fact.out (p:=p.Prime)).pos
  have hφ := Nat.cast_pos (α:=ℝ).mpr (Nat.totient_pos.mpr (Fact.out (p:=p.Prime)).pos)
  field_simp [Real.pi_ne_zero]

theorem ratio : Tendsto (fun p : ℕ => (p:ℝ)/p.totient) primes (𝓝 1) := by
  have htop : Tendsto (fun p : ℕ => (p:ℝ)-1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (b+1)] with p hp
    linarith
  have h : Tendsto (fun p : ℕ => 1+1/((p:ℝ)-1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (htop.const_div_atTop 1)
  apply (h.mono_left (show primes ≤ atTop from inf_le_left)).congr'
  rw [Filter.EventuallyEq,primes,eventually_inf_principal]
  filter_upwards [] with p
  intro hp
  change p.Prime at hp
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
  have hp' := Nat.one_lt_cast (α:=ℝ).mpr hp.one_lt
  field_simp;ring

theorem original : ∃ K : ℝ,1/32768 ≤ K ∧
    Tendsto (fun p : ℕ => (p:ℝ)^2*energy p) primes (𝓝 K) := by
  obtain ⟨D,hD⟩ := ThetaPrimeAmplitudeLimit.original
  let K := D^2/(2*π^2)
  have h : Tendsto (fun p : ℕ => (p:ℝ)^2*energy p) primes (𝓝 K) := by
    have H := (ratio.mul (hD.pow 2)).div_const (2*π^2)
    simp only [one_mul] at H
    apply H.congr'
    rw [Filter.EventuallyEq,primes,eventually_inf_principal]
    filter_upwards [eventually_gt_atTop (2:ℕ)] with p hp
    intro hpr
    let : Fact p.Prime := ⟨hpr⟩
    exact (exact_prime (Nat.Prime.odd_of_ne_two hpr hp.ne')).symm
  refine ⟨K,ge_of_tendsto h ?_,h⟩
  rw [primes,eventually_inf_principal]
  filter_upwards [ThetaEveryConductorLower.original,eventually_gt_atTop (2:ℕ)] with p H hp
  intro hpr
  let : Fact p.Prime := ⟨hpr⟩
  have L := H (Nat.Prime.odd_of_ne_two hpr hp.ne')
  rw [←at_level] at L
  have hr := Nat.cast_pos (α:=ℝ).mpr (Fact.out (p:=p.Prime)).pos
  have e := (div_le_iff₀ (show 0<(p:ℝ)^2 by positivity)).mp
    (show 1/32768/(p:ℝ)^2 ≤ energy p by simpa only [div_div] using L)
  simpa only [mul_comm] using e

#print axioms exact_prime
#print axioms original
end
end Arxiv.«2501.03234».ThetaPrimeConductorLimit
