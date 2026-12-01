import ArtinOriginalCountVariance
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

/-! A uniform exceptional proportion on every interval larger than the prime cutoff times log squared. -/

set_option pp.fullNames true

open Finset Filter Real
open scoped Topology
namespace ArtinPrimitiveRootsConjecture.TranslatedVariance

theorem prime_lower : ∀ᶠ Y : ℕ in atTop,
    1 ≤ Real.log Y ∧ (Y:ℝ) ≤ 4*Y.primeCounting*Real.log Y := by
  have sm := Real.isLittleO_log_id_atTop.bound (show (0:ℝ)<1/8 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually sm,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop 8),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with Y hsm h8 hlog
  change 1 ≤ Real.log (Y:ℝ) at hlog
  have yp : 0 < (Y:ℝ) := by linarith
  change ‖Real.log (Y:ℝ)‖ ≤ 1/8*‖(Y:ℝ)‖ at hsm
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith),Real.norm_eq_abs,abs_of_pos yp] at hsm
  have hs := Real.log_le_log (by positivity : (0:ℝ)<Y+1)
    (show (Y:ℝ)+1 ≤ 2*Y by linarith)
  rw [Real.log_mul (by norm_num) yp.ne'] at hs
  have upper := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have lower := Real.log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
  rw [Real.log_inv] at lower
  norm_num at lower
  have bound := (div_le_iff₀ (by linarith : 0<Real.log (Y:ℝ))).mp (Chebyshev.pi_ge Y)
  exact ⟨hlog,by nlinarith only [bound,hs,upper,hsm,h8,
    mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤Real.log 2 by linarith) yp.le]⟩

noncomputable def exceptions (A : ℤ) (H Y : ℕ) (ε : ℝ) : ℕ := by
  classical
  exact ((range H).filter (fun n : ℕ =>
    ε*Y.primeCounting ≤ |(count Y (A+(n:ℤ)):ℝ)-totalMean Y|)).card

theorem exception_fraction {Y H : ℕ} (A : ℤ) {ε : ℝ} (eps : 0 < ε) (hp : 0 < H)
    (yp : 0 < Y.primeCounting) (lg : 1 ≤ Real.log Y)
    (pl : (Y:ℝ) ≤ 4*Y.primeCounting*Real.log Y) :
    ((exceptions A H Y ε:ℝ)/H)*ε^2 ≤
      1/(2*Y.primeCounting:ℝ) + 12*(Y:ℝ)*(Real.log Y)^2/H := by
  have P : (0:ℝ)<Y.primeCounting := by exact_mod_cast yp
  have hH : (0:ℝ)<H := by exact_mod_cast hp
  have hY : 0 ≤ (Y:ℝ) := by positivity
  have e := original_exceptions A H Y (ε*(Y.primeCounting:ℝ)) (by positivity)
  change (exceptions A H Y ε:ℝ)*(ε*(Y.primeCounting:ℝ))^2 ≤ _ at e
  have harm := harmonic_le_one_add_log (Y^2)
  rw [Nat.cast_pow,Real.log_pow] at harm
  norm_num at harm
  have hL : (harmonic (Y^2):ℝ) ≤ 3*Real.log Y := by linarith
  push_cast at e
  have er := mul_le_mul_of_nonneg_left hL (sq_nonneg (Y:ℝ))
  have main := mul_le_mul_of_nonneg_right pl (show 0 ≤ 3*(Y:ℝ)*Real.log Y by positivity)
  have step : (Y:ℝ)^2*(harmonic (Y^2):ℝ) ≤
      12*(Y:ℝ)*(Real.log Y)^2*Y.primeCounting := by nlinarith only [er,main]
  have reduced : (exceptions A H Y ε:ℝ)*ε^2*Y.primeCounting ≤
      ((H:ℝ)+2*(Y:ℝ)^2*(harmonic (Y^2):ℝ))/2 := by
    apply (mul_le_mul_iff_right₀ P).mp
    nlinarith only [e]
  field_simp [hH.ne',P.ne']
  nlinarith only [reduced,step]

theorem original_concentration (A : ℕ → ℤ) (H : ℕ → ℕ) (hp : ∀ᶠ Y in atTop, 0 < H Y)
    (long : Tendsto (fun Y : ℕ => (Y:ℝ)*(Real.log Y)^2/H Y) atTop (𝓝 0))
    {ε : ℝ} (eps : 0 < ε) :
    Tendsto (fun Y => (exceptions (A Y) (H Y) Y ε:ℝ)/H Y) atTop (𝓝 0) := by
  have pi := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  have inv : Tendsto (fun Y : ℕ => (Y.primeCounting:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp pi
  have rhs : Tendsto (fun Y : ℕ => 1/(2*Y.primeCounting:ℝ) +
      12*(Y:ℝ)*(Real.log Y)^2/H Y) atTop (𝓝 0) := by
    convert (inv.const_mul (1/2:ℝ)).add (long.const_mul 12) using 1
    · ext Y
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    · norm_num
  have small : Tendsto (fun Y => (exceptions (A Y) (H Y) Y ε:ℝ)/H Y*ε^2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ rhs
    filter_upwards [hp,prime_lower,Nat.tendsto_primeCounting.eventually (eventually_ge_atTop 1)]
      with Y hH hL hP
    exact exception_fraction (A Y) eps hH hP hL.1 hL.2
  convert small.div_const (ε^2) using 1
  · ext Y
    exact (mul_div_cancel_right₀ _ (pow_ne_zero 2 eps.ne')).symm
  · simp

#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.original_concentration
#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.prime_lower
#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.exception_fraction

end ArtinPrimitiveRootsConjecture.TranslatedVariance
