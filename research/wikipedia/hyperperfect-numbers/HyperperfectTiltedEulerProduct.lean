import GrimmPrimeHarmonic
import research.arxiv.«1104.1579».CunninghamSelbergSieve

/-! # A Rankin bound with a tilt-independent power of the logarithm -/

open Finset Real
namespace HyperperfectNumber.Population

private theorem tilted_weight {p : ℕ} (prime : p.Prime) {d L : ℝ}
    (hd : 0 ≤ d) (half : d ≤ 1/2) (limit : d*log p ≤ L) :
    0 < 1-(p:ℝ)^(-(1-d)) ∧
    log ((1-(p:ℝ)^(-(1-d)))⁻¹) ≤ 4*(p:ℝ)⁻¹ + 4*exp L*d*(log p/p) := by
  let w := (p:ℝ)^(-(1-d))
  have pos : 0 < (p:ℝ) := by exact_mod_cast prime.pos
  have big : (2:ℝ) ≤ p := by exact_mod_cast prime.two_le
  have sq : w^2 ≤ (p:ℝ)⁻¹ := by
    rw [show w^2 = (p:ℝ)^(-(1-d)*2) by
      change ((p:ℝ)^(-(1-d)))^2 = _
      simpa only [Nat.cast_ofNat] using (rpow_mul_natCast pos.le (-(1-d)) 2).symm]
    rw [←rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have inv := inv_anti₀ (by norm_num : 0<(2:ℝ)) big
  norm_num at inv
  have wsmall : w ≤ 3/4 := by nlinarith
  have non : 0 ≤ w := rpow_nonneg pos.le _
  have wp : 0 < 1-w := by linarith
  refine ⟨wp,?_⟩
  have logb := log_le_sub_one_of_pos (inv_pos.mpr wp)
  have b : (1-w)⁻¹-1 ≤ 4*w := by
    rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ wp]
    nlinarith [mul_nonneg non (show 0 ≤ 3-4*w by linarith)]
  let u := d*log (p:ℝ)
  have up : 0 ≤ u := mul_nonneg hd (log_nonneg (by linarith))
  have lin : exp u ≤ 1+u*exp L := by
    have v := mul_le_mul_of_nonneg_right (add_one_le_exp (-u)) (exp_pos u).le
    rw [←exp_add,neg_add_cancel,exp_zero] at v
    have cmp := mul_le_mul_of_nonneg_left (exp_le_exp.mpr limit) up
    linarith
  have split : w = exp u*(p:ℝ)⁻¹ := by
    rw [show u=log p*d by dsimp [u]; ring,←rpow_def_of_pos pos,←rpow_neg_one,
      ←rpow_add pos]
    dsimp [w]; congr 1; ring
  change log ((1-w)⁻¹) ≤ _
  apply (logb.trans b).trans
  rw [split]
  calc
    _ ≤ 4*((1+u*exp L)*(p:ℝ)⁻¹) := by
      gcongr
    _ = _ := by dsimp [u]; rw [div_eq_mul_inv]; ring

theorem tilted_log_product {Y : ℕ} (hy : 2 ≤ Y) {d L : ℝ} (hd : 0 ≤ d)
    (half : d ≤ 1/2) (limit : d*log Y ≤ L) :
    (∏ p ∈ Y.primesBelow,(1-(p:ℝ)^(-(1-d)))⁻¹) ≤
      exp (4*exp 1*log (1+log Y)+8*exp L*L) := by
  have loc {p : ℕ} (hp : p ∈ Y.primesBelow) :
      0 < 1-(p:ℝ)^(-(1-d)) ∧ log ((1-(p:ℝ)^(-(1-d)))⁻¹) ≤
      4*(p:ℝ)⁻¹+4*exp L*d*(log p/p) := by
    obtain ⟨lt,prime⟩ := Nat.mem_primesBelow.mp hp
    apply tilted_weight prime hd half
    exact (mul_le_mul_of_nonneg_left (log_le_log (by exact_mod_cast prime.pos)
      (by exact_mod_cast lt.le)) hd).trans limit
  have comp := sum_le_sum (fun p (hp : p ∈ Y.primesBelow) ↦ (loc hp).2)
  rw [←log_prod (fun p hp ↦ (inv_pos.mpr (loc hp).1).ne'),sum_add_distrib,←mul_sum,←mul_sum] at comp
  have a := Grimm.SmoothIntervals.prime_reciprocal_bound hy
  have b := CunninghamChain.sieve_sum_log_div_prime_le Y (by omega) Y.primesBelow
    (fun p h ↦ ⟨Nat.prime_of_mem_primesBelow h,(Nat.mem_primesBelow.mp h).1.le⟩)
  apply (log_le_iff_le_exp (prod_pos (fun p hp ↦ inv_pos.mpr (loc hp).1))).mp
  refine comp.trans ?_
  calc
    _ ≤ 4*(exp 1*log (1+log Y))+(4*exp L*d)*(2*log Y) := by
      gcongr
    _ = 4*exp 1*log (1+log Y)+8*exp L*(d*log Y) := by ring
    _ ≤ _ := by gcongr

end HyperperfectNumber.Population

#print axioms HyperperfectNumber.Population.tilted_log_product
