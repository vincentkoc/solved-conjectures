import LehmerTotientWitnessStructure

/-! # A deterministic upper bound for the number of distinct prime factors -/

open Finset Real
namespace LehmerTotient.WitnessCounts

theorem prime_factor_count {n X : ℕ} (np : 0 < n) (nx : n ≤ X) (hx : 1 < log (X:ℝ)) :
    (n.primeFactors.card:ℝ) ≤ 6*log X/log (log X) := by
  let u := log (X:ℝ)
  let z := sqrt u
  have up : 1 < u := hx
  have zp : 0 < z := Real.sqrt_pos.mpr (by linarith)
  have zs : z^2=u := Real.sq_sqrt (by linarith)
  have z1 : 1 ≤ z := Real.le_sqrt_of_sq_le (by simpa using up.le)
  have zlog : 2*log z=log u := by
    rw [←zs,Real.log_pow]
    norm_num
  have lp : 0 < log u := Real.log_pos up
  let S := n.primeFactors.filter (fun p : ℕ ↦ z ≤ (p:ℝ))
  let T := n.primeFactors.filter (fun p : ℕ ↦ ¬ z ≤ (p:ℝ))
  have ct := card_filter_add_card_filter_not (s:=n.primeFactors) (fun p ↦ z ≤ (p:ℝ))
  change S.card+T.card=n.primeFactors.card at ct
  have ct' : (S.card:ℝ)+T.card=n.primeFactors.card := by exact_mod_cast ct
  have low : (T.card:ℝ) ≤ z+1 := by
    have inj : T ⊆ range ⌈z⌉₊ := by
      intro p hp
      have lt := lt_of_not_ge (mem_filter.mp hp).2
      exact mem_range.mpr (Nat.lt_ceil.mpr lt)
    have bound := card_le_card inj
    rw [card_range] at bound
    exact (show (T.card:ℝ) ≤ ⌈z⌉₊ by exact_mod_cast bound).trans (Nat.ceil_lt_add_one zp.le).le
  have div : (∏ p ∈ S,p) ∣ n := (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd n)
  have prodLe : ∏ p ∈ S,(p:ℝ) ≤ X := by
    rw [←Nat.cast_prod]
    exact_mod_cast (Nat.le_of_dvd np div).trans nx
  have power : z^S.card ≤ (X:ℝ) := by
    have lower : (∏ _p ∈ S,z) ≤ ∏ p ∈ S,(p:ℝ) := prod_le_prod (fun _ _ ↦ zp.le)
      (fun p hp ↦ (mem_filter.mp hp).2)
    simpa only [prod_const] using lower.trans prodLe
  have logs := Real.log_le_log (pow_pos zp _) power
  rw [Real.log_pow] at logs
  have high : (S.card:ℝ)*log u ≤ 2*u := by
    have := congrArg (fun x : ℝ ↦ (S.card:ℝ)*x) zlog
    change (S.card:ℝ)*log z ≤ u at logs
    linarith only [this,logs]
  have logz := Real.log_le_sub_one_of_pos zp
  have bound : (T.card:ℝ)*log u ≤ 4*u := by
    have h1 := mul_le_mul_of_nonneg_right low lp.le
    have h2 := mul_le_mul_of_nonneg_left (show log u ≤ 2*z by linarith only [zlog,logz])
      (show 0 ≤ z+1 by positivity)
    nlinarith only [h1,h2,zs,z1,mul_nonneg zp.le (sub_nonneg.mpr z1)]
  apply (le_div_iff₀ lp).mpr
  change (n.primeFactors.card:ℝ)*log u ≤ 6*u
  rw [←ct',add_mul]
  linarith only [high,bound]

end LehmerTotient.WitnessCounts

#print axioms LehmerTotient.WitnessCounts.prime_factor_count
