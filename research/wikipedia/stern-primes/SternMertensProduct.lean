import SternPrimeLogWeight
import GrimmPrimeHarmonic

/-! # An elementary Mertens product bound for the Stern sieve -/

open Finset Real Grimm.SmoothIntervals
namespace SternPrime.QuadraticSieve

theorem prime_product_lower {k : ℕ} (hk : 2≤k) :
    exp (-4)/(1+log k) ≤ ∏ p ∈ k.primesBelow, (1-(p:ℝ)⁻¹) := by
  let L := log (k:ℝ)
  let t := 1/L
  let w := powerWeight (1+t)
  have lp : 0<L := log_pos (by exact_mod_cast (show 1<k by omega))
  have tp : 0<t := by dsimp [t]; positivity
  have small {p : ℕ} (hp : p.Prime) : ‖w p‖ < 1 := by
    change ‖(p:ℝ)^(-(1+t))‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.rpow_neg (Nat.cast_nonneg _)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by linarith))
  have smooth := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric (f:=w) small k).2
  have summ : Summable (fun n : ℕ => w n) := Real.summable_nat_rpow.mpr (by linarith)
  have pbound := smooth.tsum_eq ▸ summ.tsum_subtype_le (fun n : ℕ => w n) k.smoothNumbers
    (fun n => show 0 ≤ (n:ℝ)^(-(1+t)) by positivity)
  have fac (p : ℕ) (hp : p ∈ k.primesBelow) : 0 < 1-w p := by
    have h := (le_abs_self (w p)).trans_lt (small (Nat.prime_of_mem_primesBelow hp))
    linarith
  have upper : (∏ p ∈ k.primesBelow, (1-w p))⁻¹ ≤ 1+L := by
    rw [← prod_inv_distrib]
    simpa [t] using pbound.trans (zeta_upper tp)
  let u (p : ℕ) := log (p:ℝ)/p
  have each (p : ℕ) (hp : p ∈ k.primesBelow) :
      1-w p ≤ (1-(p:ℝ)⁻¹)*exp (2*t*u p) := by
    have pr := Nat.prime_of_mem_primesBelow hp
    have pp : 0 < (p:ℝ) := by exact_mod_cast pr.pos
    have le : (p:ℝ)⁻¹ ≤ 1/2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast pr.two_le)
    have f : 0≤1-(p:ℝ)⁻¹ := by linarith
    have wexp : w p = (p:ℝ)⁻¹ * exp (-(t*log p)) := by
      change (p:ℝ)^(-(1+t))=_
      rw [show -(1+t) = -1 + -t by ring,Real.rpow_add pp,Real.rpow_neg_one,Real.rpow_def_of_pos pp]
      congr 2 <;> ring
    have dec := add_one_le_exp (-(t*log p))
    have d := mul_le_mul_of_nonneg_left dec (inv_nonneg.mpr pp.le)
    have delta : (p:ℝ)⁻¹ - w p ≤ t*u p := by
      rw [wexp]; dsimp [u]; rw [div_eq_mul_inv]; linarith only [d]
    have tu : 0≤t*u p := mul_nonneg tp.le (div_nonneg (log_natCast_nonneg _) pp.le)
    have bias := mul_le_mul_of_nonneg_right le tu
    have major := mul_le_mul_of_nonneg_left (add_one_le_exp (2*t*u p)) f
    linarith only [delta,bias,major]
  have all := prod_le_prod (fun p h => (fac p h).le) each
  rw [prod_mul_distrib,←Real.exp_sum,←mul_sum] at all
  have eb : 2*t*(∑ p ∈ k.primesBelow, u p) ≤ 4 := by
    have h := mul_le_mul_of_nonneg_left (prime_log_weight k (by omega)) (by positivity : 0≤2*t)
    calc
      _ ≤ 2*t*(2*L) := h
      _ = _ := by dsimp [t]; field_simp; norm_num
  have mass : 0≤∏ p ∈ k.primesBelow,(1-(p:ℝ)⁻¹) := prod_nonneg fun p h => by
    have pp : (1:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primesBelow h).one_le
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ pp)
  have b := all.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr eb) mass)
  have pos := prod_pos fac
  have divb : 1/(1+L) ≤ ∏ p ∈ k.primesBelow,(1-w p) := by
    apply (div_le_iff₀ (by linarith : 0<1+L)).mpr
    have h := (inv_le_iff_one_le_mul₀ pos).mp upper
    linarith only [h]
  have total := divb.trans b
  rw [exp_neg,div_eq_mul_inv,mul_comm (exp 4)⁻¹]
  change (1+L)⁻¹*(exp 4)⁻¹ ≤ _
  rw [←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  simpa only [one_div] using total

end SternPrime.QuadraticSieve

#print axioms SternPrime.QuadraticSieve.prime_product_lower
