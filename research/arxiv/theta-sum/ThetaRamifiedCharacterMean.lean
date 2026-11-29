import ThetaPrimeCharacterRMS
import ThetaPrimeConductorLimit
import ThetaRamifiedMomentBudget

/-! The probability-normalized character norm appropriate to every primitive odd conductor layer. -/
namespace Arxiv.«2501.03234».ThetaRamifiedCharacterMean
open Finset Filter Real Complex DirichletCharacter ThetaPrimitiveMomentLower ThetaSpectralVariance
open ThetaAllConductorEnergy ThetaConductorDecay ThetaDirichletEuler
noncomputable section

abbrev Char (q : ℕ) := DirichletCharacter ℂ q
def avg {q : ℕ} (f : Char q → ℂ) : ℝ := Real.sqrt (((good q).card:ℝ)⁻¹)*‖ThetaPrimeCharacterRMS.vec f‖
def target {q : ℕ} [NeZero q] (χ : Char q) := (2-χ 2)^2*(∑' n,weight χ n)*LFunction χ 1^2
def pop (q : ℕ) : ℝ := q*((good q).card:ℝ)/(q.totient:ℝ)^2

theorem avg_nonneg {q : ℕ} (f : Char q → ℂ) : 0≤avg f := mul_nonneg (sqrt_nonneg _) (norm_nonneg _)
theorem square {q : ℕ} (f : Char q → ℂ) : avg f^2=((good q).card:ℝ)⁻¹*∑ χ∈good q,‖f χ‖^2 := by
  rw [avg,mul_pow,sq_sqrt (by positivity),EuclideanSpace.norm_sq_eq]
  congr 1
  exact sum_attach (good q) (fun χ => ‖f χ‖^2)

theorem distance {q : ℕ} (f g : Char q → ℂ) : |avg f-avg g|≤avg (fun χ => f χ-g χ) := by
  let v := @ThetaPrimeCharacterRMS.vec q
  have eq : v (fun χ => f χ-g χ)=v f-v g := rfl
  change |Real.sqrt _*‖v f‖-Real.sqrt _*‖v g‖|≤Real.sqrt _*‖v (fun χ => f χ-g χ)‖
  rw [←mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _),eq]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ..) (sqrt_nonneg _)

theorem close {q : ℕ} {ε : ℝ} (he : 0≤ε) (f g : Char q → ℂ)
    (H : ∑ χ∈good q,‖f χ-g χ‖^2≤ε^2*(good q).card) : |avg f-avg g|≤ε := by
  apply (distance f g).trans
  by_cases h : (good q).card=0
  · simp [avg,h,he]
  have hp := Nat.cast_pos (α:=ℝ).mpr (Nat.pos_of_ne_zero h)
  have e : (avg (fun χ => f χ-g χ))^2≤ε^2 := by
    rw [square,←div_eq_inv_mul,div_le_iff₀ hp]
    exact H
  nlinarith only [e,he,avg_nonneg (fun χ => f χ-g χ)]

theorem population_pos : ∀ᶠ q : ℕ in atTop,_root_.Odd q → 0<(good q).card := by
  filter_upwards [ThetaRamifiedMomentBudget.population,ThetaPrimitiveMomentScale.parameters] with q h P
  intro ho
  have z : 0<ThetaPrimitiveMomentScale.scale q := by linarith only [P.1]
  exact_mod_cast (pow_pos z 123).trans_le (h ho)

theorem population_le {q : ℕ} [NeZero q] (ho : _root_.Odd q) : pop q≤1 := by
  have hφ := Nat.cast_pos (α:=ℝ).mpr (Nat.totient_pos.mpr ho.pos)
  rw [pop,div_le_one (by positivity)]
  exact ThetaExactPrimitivePopulation.good_upper ho

private theorem two {q : ℕ} [NeZero q] (ho : _root_.Odd q) (χ : Char q) :
    ‖(2:ℂ)-χ 2‖^2=5-4*(χ 2).re := by
  have u : ‖χ 2‖=1 := χ.unit_norm_eq_one (ZMod.unitOfCoprime 2 ho.coprime_two_left)
  have hz : normSq (χ 2)=1 := by rw [←Complex.sq_norm,u];norm_num
  rw [Complex.sq_norm,normSq_sub,hz]
  norm_num [Complex.normSq_apply,Complex.mul_re]
  ring

private theorem each {q : ℕ} [NeZero q] (ho : _root_.Odd q) (hq : 1<q) (χ : Char q) (hc : χ∈good q) :
    ‖ThetaLevelCoefficients.value χ‖^2=‖target χ‖^2/(π^2*q*(q.totient:ℝ)^2) := by
  obtain ⟨hod,hpr⟩ := (mem_good _).mp hc
  rw [primitive_value χ hpr (ThetaOddCharacterMean.ne_one hod) ho,odd_magnitude χ hpr ho hq hod]
  simp only [target,norm_mul,norm_pow,two ho χ,div_pow,mul_pow,sq_sqrt (Nat.cast_nonneg q)]
  ring

theorem exact {q : ℕ} [NeZero q] (ho : _root_.Odd q) (hq : 1<q) (hg : 0<(good q).card) :
    (q:ℝ)^2*energy q=pop q*(avg (q:=q) target)^2/π^2 := by
  classical
  let e : {χ // χ∈good q} → Mode := fun χ => ⟨q,NeZero.pos _,χ.val,((mem_good _).mp χ.prop).2⟩
  have hi : Function.Injective e := by
    intro χ ψ h;apply Subtype.ext;simpa only [e,Mode.mk.injEq,heq_eq_eq,true_and] using h
  have H : energy q=(∑ χ∈good q,‖target χ‖^2)/(π^2*q*(q.totient:ℝ)^2) := by
    rw [at_level]
    change (∑ u∈(good q).attach.image e,u.mass)=_
    rw [sum_image hi.injOn,←sum_attach (good q) (fun χ => ‖target χ‖^2),sum_div]
    exact sum_congr rfl (fun χ _ => each ho hq χ.val χ.prop)
  rw [H,pop,square]
  have hq := Nat.cast_pos (α:=ℝ).mpr ho.pos
  have hφ := Nat.cast_pos (α:=ℝ).mpr (Nat.totient_pos.mpr ho.pos)
  have hG := Nat.cast_pos (α:=ℝ).mpr hg
  field_simp [Real.pi_ne_zero]
  <;> ring

#print axioms close
#print axioms population_le
#print axioms exact
end
end Arxiv.«2501.03234».ThetaRamifiedCharacterMean
