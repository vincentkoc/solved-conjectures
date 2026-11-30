import LemoinePrimeDivisorMean
import LemoineRepresentationSieve

/-! # Fourth moment of the excluded-prime factor in Lemoine's sieve -/

open Finset Real
namespace Lemoine.RepresentationCounts

noncomputable def correction (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors,inverseFactor p

theorem inverseFactor_bounds {p : ℕ} (hp : p.Prime) :
    1 ≤ inverseFactor p ∧ inverseFactor p^4 ≤ 1+30/(p:ℝ) := by
  have two : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have pos : (0:ℝ)<p := by linarith
  have gap : 0<(p:ℝ)-1 := by linarith
  have eq : inverseFactor p = 1+1/((p:ℝ)-1) := by
    dsimp [inverseFactor]; field_simp; ring
  rw [eq]
  have cmp : 1/((p:ℝ)-1) ≤ 2/p := (div_le_div_iff₀ gap pos).mpr (by linarith)
  let t : ℝ := 2/p
  have tpos : 0 ≤ t := by dsimp [t]; positivity
  have tle : t ≤ 1 := (div_le_one pos).mpr two
  refine ⟨by linarith [one_div_pos.mpr gap],?_⟩
  calc
    _ ≤ (1+t)^4 := pow_le_pow_left₀ (by positivity) (by linarith only [cmp]) _
    _ ≤ 1+15*t := by
      have := mul_nonneg (mul_nonneg tpos (sub_nonneg.mpr tle)) (by positivity : 0 ≤ t^2+5*t+11)
      nlinarith only [this]
    _ = _ := by dsimp [t]; ring

private theorem inverse_square_sum (Y : ℕ) :
    ∑ p ∈ Y.primesLE, 1/(p:ℝ)^2 ≤ 1 := by
  have tail (Z : ℕ) (hZ : 1 ≤ Z) :
      ∑ p ∈ Ioc 1 Z, 1/(p:ℝ)^2 ≤ 1-1/(Z:ℝ) := by
    induction Z, hZ using Nat.le_induction with
    | base => simp
    | succ Z hZ ih =>
      rw [sum_Ioc_succ_top hZ]
      have pos : (0:ℝ) < Z := by exact_mod_cast hZ
      push_cast
      have step : 1/((Z:ℝ)+1)^2 ≤ 1/(Z:ℝ)-1/((Z:ℝ)+1) := by field_simp; nlinarith
      linarith
  by_cases hY : 1 ≤ Y
  · have sub : Y.primesLE ⊆ Ioc 1 Y := fun p hp ↦ mem_Ioc.mpr
      ⟨(Nat.prime_of_mem_primesLE hp).one_lt,Nat.le_of_mem_primesLE hp⟩
    exact ((sum_le_sum_of_subset_of_nonneg sub (fun p _ _ ↦ by positivity)).trans (tail Y hY)).trans
      (sub_le_self _ (by positivity))
  · have : Y=0 := by omega
    simp [this]

/-- The fourth moment stays bounded on every interval from one to Y.
The fourth power is the one needed after squaring the two-residue sieve. -/
theorem correction_moment (Y : ℕ) :
    ∑ n ∈ Ioc 0 Y, correction n^4 ≤ (Y:ℝ)*exp 30 := by
  let a (p : ℕ) : ℝ := 30/p
  have major := prime_divisor_mean a (fun p ↦ by dsimp [a]; positivity) Y
  have lhs (n : ℕ) : correction n^4 ≤ ∏ p ∈ n.primeFactors,(1+a p) := by
    rw [correction,←prod_pow]
    exact prod_le_prod (fun p hp ↦ by positivity)
      (fun p hp ↦ (inverseFactor_bounds (Nat.prime_of_mem_primeFactors hp)).2)
  have compare : ∏ p ∈ Y.primesLE,(1+a p/(p:ℝ)) ≤ exp 30 := by
    calc
      _ ≤ ∏ p ∈ Y.primesLE, exp (a p/(p:ℝ)) := prod_le_prod
        (fun p _ ↦ by dsimp [a]; positivity) (fun p _ ↦ by linarith only [add_one_le_exp (a p/(p:ℝ))])
      _ = exp (∑ p ∈ Y.primesLE, a p/(p:ℝ)) := (exp_sum ..).symm
      _ ≤ _ := exp_le_exp.mpr (by
        have eq (p : ℕ) : a p/(p:ℝ) = 30*(1/(p:ℝ)^2) := by dsimp [a]; ring
        simp_rw [eq]; rw [← mul_sum]; linarith only [inverse_square_sum Y])
  exact ((sum_le_sum fun n _ ↦ lhs n).trans major).trans (mul_le_mul_of_nonneg_left compare (Nat.cast_nonneg Y))

end Lemoine.RepresentationCounts

#print axioms Lemoine.RepresentationCounts.inverseFactor_bounds
#print axioms Lemoine.RepresentationCounts.correction_moment
