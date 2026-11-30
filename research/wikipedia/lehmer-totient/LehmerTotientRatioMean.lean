import LemoinePrimeDivisorMean

/-! # A uniform first moment for the reciprocal totient ratio -/

open Finset Real
namespace LehmerTotient.WitnessCounts

private noncomputable def weight (p : ℕ) : ℝ := 1/((p-1:ℕ):ℝ)

private theorem ratio_product {n : ℕ} (np : 0 < n) :
    (n:ℝ)/n.totient = ∏ p ∈ n.primeFactors, (1+weight p) := by
  let D : ℝ := ∏ p ∈ n.primeFactors, ((p-1:ℕ):ℝ)
  have pos : 0 < D := prod_pos fun p hp ↦ by
    exact_mod_cast Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have tp : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr np
  have h : (n.totient:ℝ)*(∏ p ∈ n.primeFactors,(p:ℝ)) = n*D := by
    dsimp only [D]
    have eq := congrArg (fun x : ℕ ↦ (x:ℝ)) (Nat.totient_mul_prod_primeFactors n)
    simpa only [Nat.cast_mul,Nat.cast_prod] using eq
  have frac {p : ℕ} (hp : p ∈ n.primeFactors) : 1+weight p = (p:ℝ)/((p-1:ℕ):ℝ) := by
    have pp := (Nat.prime_of_mem_primeFactors hp).two_le
    have r : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
    dsimp only [weight]
    rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
    field_simp [ne_of_gt (sub_pos.mpr r)]
    ring
  rw [prod_congr rfl (fun p hp ↦ frac hp),prod_div_distrib]
  exact (div_eq_div_iff tp.ne' pos.ne').mpr (by linarith only [h])

private theorem weight_sum (Y : ℕ) : ∑ p ∈ Y.primesLE,weight p/(p:ℝ) ≤ 1 := by
  have telescope (Z : ℕ) (hz : 1 ≤ Z) : ∑ p ∈ Ioc 1 Z,weight p/(p:ℝ) = 1-1/(Z:ℝ) := by
    induction Z,hz using Nat.le_induction with
    | base => norm_num
    | succ Z hz ih =>
      rw [sum_Ioc_succ_top hz,ih]
      have zp : (0:ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
      simp only [weight,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      field_simp
      ring
  by_cases hz : 1 ≤ Y
  · calc
      _ ≤ ∑ p ∈ Ioc 1 Y,weight p/(p:ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_lt,Nat.le_of_mem_primesLE hp⟩
        · intro p _ _;dsimp [weight];positivity
      _ ≤ 1 := by rw [telescope Y hz];exact sub_le_self _ (by positivity)
  · have : Y=0 := by omega
    simp [this]

theorem totient_ratio_mean (Y : ℕ) :
    ∑ n ∈ Ioc 0 Y,(n:ℝ)/n.totient ≤ Y*Real.exp 1 := by
  have mean := Lemoine.RepresentationCounts.prime_divisor_mean weight (fun p ↦ by dsimp [weight];positivity) Y
  have factor : (∏ p ∈ Y.primesLE, (1+weight p/(p:ℝ))) ≤ Real.exp 1 := by
    calc
      _ ≤ ∏ p ∈ Y.primesLE, Real.exp (weight p/(p:ℝ)) := by
        apply prod_le_prod
        · intro p _;dsimp [weight];positivity
        · intro p _;linarith only [Real.add_one_le_exp (weight p/(p:ℝ))]
      _ = _ := (Real.exp_sum ..).symm
      _ ≤ _ := Real.exp_le_exp.mpr (weight_sum _)
  calc
    _ = _ := sum_congr rfl (fun n hn ↦ ratio_product (mem_Ioc.mp hn).1)
    _ ≤ _ := mean
    _ ≤ _ := mul_le_mul_of_nonneg_left factor (Nat.cast_nonneg _)

end LehmerTotient.WitnessCounts

#print axioms LehmerTotient.WitnessCounts.totient_ratio_mean
