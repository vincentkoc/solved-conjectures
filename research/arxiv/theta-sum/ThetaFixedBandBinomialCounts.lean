import ThetaThreePrimeGapWindow
import Mathlib.Data.Nat.Choose.Bounds

/-! The exact prime number theorem for subsets of any fixed size inside one dyadic band. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaFixedBandBinomialCounts
open ThetaDyadicTripleConductors (band)
open ThetaNaturalPrimeMeans (ProgressionMangoldt)

lemma weight_zero : Tendsto (fun x : ℕ => log (x:ℝ)/x) atTop (𝓝 0) := by
  have L := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  simpa only [Function.comp_def,Real.rpow_one] using L

theorem original (hAP : ProgressionMangoldt) (k : ℕ) :
    Tendsto (fun x : ℕ => (((band 1 x).card.choose k:ℕ):ℝ)*(log x/x)^k) atTop (𝓝 (1/(k.factorial:ℝ))) := by
  let n (x : ℕ) := (band 1 x).card
  let w (x : ℕ) := log (x:ℝ)/x
  have cnt : Tendsto (fun x => (n x:ℝ)*w x) atTop (𝓝 1) := by
    simpa only [n,w,mul_div_assoc,Nat.cast_one] using ThetaThreePrimeGapWindow.count_limit hAP (k:=1) (by decide)
  have z : Tendsto w atTop (𝓝 0) := weight_zero
  have head : Tendsto (fun x => ((n x+1-k:ℕ):ℝ)*w x) atTop (𝓝 1) := by
    have A := cnt.sub (z.const_mul (k:ℝ))
    have B := cnt.add z
    rw [mul_zero,sub_zero] at A
    rw [add_zero] at B
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' A B
    all_goals filter_upwards [eventually_ge_atTop 1] with x hx
    all_goals have pos : 0≤w x := div_nonneg (log_nonneg (by exact_mod_cast hx)) (Nat.cast_nonneg _)
    · have e : (n x:ℝ)≤((n x+1-k:ℕ):ℝ)+k := by exact_mod_cast (show n x≤n x+1-k+k by omega)
      nlinarith only [mul_le_mul_of_nonneg_right e pos]
    · have e : ((n x+1-k:ℕ):ℝ)≤(n x:ℝ)+1 := by exact_mod_cast (show n x+1-k≤n x+1 by omega)
      nlinarith only [mul_le_mul_of_nonneg_right e pos]
  have A := (head.pow k).div_const (k.factorial:ℝ)
  have B := (cnt.pow k).div_const (k.factorial:ℝ)
  rw [one_pow] at A B
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' A B
  all_goals filter_upwards [eventually_ge_atTop 1] with x hx
  all_goals have pos : 0≤w x := div_nonneg (log_nonneg (by exact_mod_cast hx)) (Nat.cast_nonneg _)
  · simpa only [mul_pow,div_mul_eq_mul_div,←mul_div_right_comm] using
      (mul_le_mul_of_nonneg_right (Nat.pow_le_choose (α:=ℝ) k (n x)) (pow_nonneg pos k))
  · simpa only [mul_pow,div_mul_eq_mul_div,←mul_div_right_comm] using
      (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div (α:=ℝ) k (n x)) (pow_nonneg pos k))

end Arxiv.«2501.03234».ThetaFixedBandBinomialCounts
#print axioms Arxiv.«2501.03234».ThetaFixedBandBinomialCounts.original
