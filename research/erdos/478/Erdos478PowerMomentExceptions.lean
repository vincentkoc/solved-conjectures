import Erdos478MomentPrimeCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Polynomially few failures of a power bound for every window -/
namespace Erdos478.PrimeSpacing
open Real Filter Topology Finset
open scoped Classical
noncomputable section

def PowerMoment (b : ℝ) (p : ℕ) := binSum p p*(p:ℝ)^b≤1

def powerExceptions (b : ℝ) (X : ℕ) := (Nat.primesLE X).filter fun p => ¬PowerMoment b p

theorem power_exception_bound {b : ℝ} (hb : 0≤b) {X : ℕ} (hx : 2≤X) :
    ((powerExceptions b X).card:ℝ) ≤ (384/(log 2)^2)*(X:ℝ)^b*(log X)^2 := by
  let E := powerExceptions b X
  have per (p : ℕ) (h : p∈E) : log (2:ℝ)≤(binSum p X*log p)*(X:ℝ)^b := by
    obtain ⟨hm,bad⟩ := mem_filter.mp h
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hm
    have w : 1≤binSum p X*(X:ℝ)^b := (lt_of_not_ge bad).le.trans
      (mul_le_mul (binSum_mono p le) (Real.rpow_le_rpow (Nat.cast_nonneg p) (by exact_mod_cast le) hb)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sum_nonneg fun _ _ => weight_nonneg ..))
    have l := log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast pr.two_le : (2:ℝ)≤p)
    have z := mul_le_mul w l (log_nonneg (by norm_num : (1:ℝ)≤2))
      (show 0≤binSum p X*(X:ℝ)^b by exact zero_le_one.trans w)
    linarith only [z]
  have sum := sum_le_sum per
  rw [sum_const,nsmul_eq_mul,←sum_mul] at sum
  have total := sum.trans (mul_le_mul_of_nonneg_right (all_bins_budget E hx) (rpow_nonneg (Nat.cast_nonneg _) _))
  have pos := log_pos (by norm_num : (1:ℝ)<2)
  change (E.card:ℝ)≤_
  calc _ ≤ ((384/log 2)*(log X)^2*(X:ℝ)^b)/log 2 := (le_div_iff₀ pos).mpr total
       _ = _ := by ring

theorem power_exceptions_sparse {b r : ℝ} (hb : 0≤b) (br : b<r) :
    ∀ᶠ X : ℕ in atTop, ((powerExceptions b X).card:ℝ)≤(X:ℝ)^r/2 := by
  have decay := (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr br)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim : Tendsto (fun X : ℕ => (384/(log 2)^2)*((log (X:ℝ))^2/(X:ℝ)^(r-b))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_two,mul_zero] using decay.const_mul (384/(log 2)^2)
  filter_upwards [eventually_ge_atTop 2,lim.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with X hx lt
  have pos : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  rw [←mul_div_assoc,div_lt_iff₀ (Real.rpow_pos_of_pos pos _)] at lt
  have major := mul_le_mul_of_nonneg_right lt.le (Real.rpow_nonneg pos.le b)
  apply (power_exception_bound hb hx).trans
  rw [show r=(r-b)+b by ring, Real.rpow_add pos]
  linarith only [major]

#print axioms PowerMoment
#print axioms powerExceptions
#print axioms power_exception_bound
#print axioms power_exceptions_sparse
end
end Erdos478.PrimeSpacing
