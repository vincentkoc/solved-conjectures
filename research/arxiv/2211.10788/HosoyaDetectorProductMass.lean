import HosoyaDetectorProducts
import CunninghamLongPrefixBinomial
import Mathlib.NumberTheory.Harmonic.Bounds

/-! A lower bound for the product-sieve denominator using the local Pell densities. -/
namespace Arxiv.«2211.10788».HosoyaDetectorSieve
open Finset Real CunninghamChain.CyclicSieve
open scoped Classical
noncomputable section

theorem survivor_weight {k r X : ℕ} (A : ℕ) (big : 44<2*k) (rp : 0<r)
    (supply : (k:ℝ) ≤ 2*((tests (2*k)).card:ℝ)*log (2*(k:ℝ)))
    (wide : 1 ≤ (k:ℝ)*log 2/(32*r*log (16*(k:ℝ)^2)))
    (level : ((4*k)^r)^2 ≤ X) :
    ((survivors (2*k) X A).card:ℝ)*((k:ℝ)*log 2/(32*r*log (16*(k:ℝ)^2)))^r ≤
      6*X*(1+log X) := by
  let K := (tests (2*k)).card
  let Z := 16*(k:ℝ)^2
  let W := (k:ℝ)*log 2/(32*r*log Z)
  have kr : (1:ℝ) ≤ k := by exact_mod_cast (show 1≤k by omega)
  have kp : (0:ℝ)<k := by linarith
  have rr : (0:ℝ)<r := by exact_mod_cast rp
  have zp : 1<Z := by dsimp [Z];nlinarith [sq_nonneg ((k:ℝ)-1)]
  have lz := log_pos zp
  have zl : 2*log (2*(k:ℝ)) ≤ log Z := by
    calc
      _ = log ((2*(k:ℝ))^2) := by rw [log_pow];norm_num
      _ ≤ _ := log_le_log (by positivity) (by dsimp [Z];nlinarith only [sq_nonneg (k:ℝ)])
  have num : (k:ℝ)*log 2 ≤ K*log Z := calc
    _ ≤ (k:ℝ)*1 := mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) kp.le
    _ ≤ 2*(K:ℝ)*log (2*(k:ℝ)) := by simpa [K] using supply
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left zl (Nat.cast_nonneg (α:=ℝ) K)]
  have cmp : W ≤ (K:ℝ)/(32*r) := calc
    _ ≤ ((K:ℝ)*log Z)/(32*r*log Z) := div_le_div_of_nonneg_right num (by positivity)
    _ = _ := by field_simp [ne_of_gt lz]
  have enough : 2*r ≤ K := by
    have den := (le_div_iff₀ (by positivity : 0<32*(r:ℝ))).mp (wide.trans cmp)
    exact_mod_cast (show 2*(r:ℝ) ≤ K by linarith)
  have floor : (k:ℝ) ≤ 4*((k/3:ℕ):ℝ) := by exact_mod_cast (show k ≤ 4*(k/3) by omega)
  have density : 1/16 ≤ ((k/3:ℕ):ℝ)/(4*k) := by rw [le_div_iff₀ (by positivity)];linarith only [floor]
  have raw : W ≤ (K/(2*(r:ℝ)))*(((k/3:ℕ):ℝ)/(4*k)) := by
    calc
      _ ≤ (K:ℝ)/(32*r) := cmp
      _ = (K/(2*(r:ℝ)))*(1/16) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left density (by positivity)
  have amp : W^r ≤ (K.choose r:ℝ)*(((k/3:ℕ):ℝ)/(4*k))^r := by
    calc
      _ ≤ _ := pow_le_pow_left₀ (show 0≤W from zero_le_one.trans wide) raw r
      _ = _ := mul_pow ..
      _ ≤ _ := mul_le_mul_of_nonneg_right (binomial_mass rp enough) (by positivity)
  let Y := ((4*k)^r)^2
  have yp : 0<Y := by dsimp [Y];exact pow_pos (pow_pos (by omega) _) _
  have yx : (Y:ℝ)≤X := by exact_mod_cast level
  have lx : 0≤ log (X:ℝ) := log_nonneg (by exact_mod_cast (show 1≤X by omega))
  have harm := (harmonic_le_one_add_log Y).trans
    (add_le_add_right (log_le_log (by exact_mod_cast yp : 0<(Y:ℝ)) yx) 1)
  have upper := (mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg (α:=ℝ) Y)).trans
    (mul_le_mul_of_nonneg_right yx (by linarith))
  apply ((mul_le_mul_of_nonneg_left amp (Nat.cast_nonneg _)).trans (survivor_binomial_bound k r X A big)).trans
  change 2*((X:ℝ)+2*(Y:ℝ)*(harmonic Y:ℝ)) ≤ _
  nlinarith only [upper,mul_nonneg (Nat.cast_nonneg (α:=ℝ) X) lx]

#print axioms survivor_weight
end
end Arxiv.«2211.10788».HosoyaDetectorSieve
