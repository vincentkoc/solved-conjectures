import Green39PrimeCoverChance
import Green39PrimeWindowScales

/-!
# A finite comparison at the prime covering window

At a budget bounded by k times a level L, the finite-population correction to the
vacancy exponent is at most L(1+L)/(k-1-L).
-/

open Finset Real Green39FixedTemplateMeans Green39PrimeVacancyVariance Green39PrimeCoverChance
open Green39IndependentSliceProbability Green39CouponWindowScale
open scoped Pointwise Classical

namespace Green39PrimeWindowComparison

theorem critical_mean {p : ℕ} [NeZero p] (T : Finset (ZMod p)) (k : ℕ) (big : k^2≤p)
    {L : ℝ} (kp : 0<k) (mp : (T.card:ℝ)≤k*L) (dep : (1+L)/(k:ℝ)<1) :
    (k:ℝ)^2*exp (-(L + L*((1+L)/k)/(1-(1+L)/k))) ≤ meanCount p T.card k := by
  let m := T.card
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  have sq : (k:ℝ)^2≤p := by exact_mod_cast big
  have mn : 0≤(m:ℝ) := by positivity
  have ln : 0≤L := nonneg_of_mul_nonneg_right (mn.trans mp) kr
  have diff : 0<(k:ℝ)-1-L := by have := (div_lt_iff₀ kr).mp dep;linarith
  have dc : (k:ℝ)*(k-1-L) ≤ (p:ℝ)-k-m := by nlinarith only [sq,mp]
  have pos := (mul_pos kr diff).trans_le dc
  have room : k+T.card<p := by exact_mod_cast (show (k:ℝ)+m<p by linarith only [pos])
  have low := mean_bound T (k:=k) (by simpa using room)
  rw [ZMod.card, exact_mean] at low
  have cap : (k:ℝ)*m/(p-k-m) ≤ (k:ℝ)*L/(k-1-L) := by
    calc
      _ ≤ (k:ℝ)*m/(k*(k-1-L)) := div_le_div_of_nonneg_left (mul_nonneg kr.le mn) (mul_pos kr diff) dc
      _ = (m:ℝ)/(k-1-L) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right mp diff.le
  have identity : (k:ℝ)*L/(k-1-L) = L + L*((1+L)/k)/(1-(1+L)/k) := by
    rw [show 1-(1+L)/(k:ℝ) = ((k:ℝ)-1-L)/k by field_simp;ring,
      ← mul_div_assoc, div_div_div_cancel_right₀ kr.ne']
    field_simp [diff.ne'];ring
  rw [identity] at cap
  refine (mul_le_mul sq (exp_le_exp.mpr (neg_le_neg cap)) (exp_pos _).le (Nat.cast_nonneg p)).trans ?_
  simpa [neg_div, m] using low

theorem critical_scale {p m k : ℕ} (upper : p<(k+1)^2) :
    scale p m k ≤ 1+2*((k:ℝ)+1) := by
  have dep : ((p-m-k:ℕ):ℝ)≤p := by exact_mod_cast (show p-m-k≤p by omega)
  have bd : (p:ℝ) ≤ ((k:ℝ)+1)^2 := by exact_mod_cast upper.le
  have kp : 0<(k:ℝ)+1 := by positivity
  unfold scale
  have cap : 2*((p-m-k:ℕ):ℝ)/((k:ℝ)+1) ≤ 2*((k:ℝ)+1) :=
    (div_le_iff₀ kp).mpr (by nlinarith only [dep,bd])
  linarith

#print axioms critical_mean
#print axioms critical_scale

end Green39PrimeWindowComparison
