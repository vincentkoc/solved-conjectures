import NearSquareValuationLayers
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! All translated values carry at least the ordinary factorial logarithmic mass. -/
namespace PrimesAndPerfectSquares.PrimitiveFactors
open Finset Real

noncomputable def mass (A N : ℕ) : ℝ := ∑ i ∈ range N, log (nearValue (A+i))
noncomputable def primeWeight (n p : ℕ) : ℝ := ((nearValue n).factorization p:ℝ)*log p
noncomputable def smallWeight (n K : ℕ) : ℝ := ∑ p ∈ Nat.primesLE K,primeWeight n p
def hasLarge (n K : ℕ) : Prop := ∃ p ∈ (nearValue n).primeFactors, K < p
noncomputable def largeInputs (A N K : ℕ) : Finset ℕ :=
  open Classical in (range N).filter (fun i => hasLarge (A+i) K)

theorem value_nonneg (n : ℕ) : 0 ≤ log (nearValue n) :=
  log_nonneg (by exact_mod_cast (show 1 ≤ nearValue n by simp [nearValue]))

theorem weight_nonneg (n p : ℕ) : 0 ≤ primeWeight n p := by
  by_cases zero : p=0
  · simp [primeWeight,zero]
  · exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero))

theorem mass_lower (A N : ℕ) (hN : 0<N) :
    2*N*log N-(2+log 2)*N ≤ mass A N := by
  have term (i : ℕ) : 2*log ((i:ℝ)+1)-log 2 ≤ log (nearValue (A+i)) := by
    have p : (0:ℝ) < (i:ℝ)+1 := by positivity
    have eq : ((i:ℝ)+1)^2/2 ≤ (nearValue (A+i):ℝ) := by
      simp only [nearValue,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
      nlinarith [sq_nonneg ((i:ℝ)-1),show (0:ℝ)≤A*i by positivity,show (0:ℝ)≤A by positivity]
    have h := log_le_log (show 0<((i:ℝ)+1)^2/2 by positivity) eq
    rwa [log_div (pow_ne_zero 2 p.ne') (by norm_num),log_pow,Nat.cast_ofNat] at h
  have sumlog (n : ℕ) : ∑ i ∈ range n, log ((i:ℝ)+1) = log n.factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,Nat.factorial_succ,Nat.cast_mul,log_mul] <;> first | positivity | simp [add_comm]
  have lower := sum_le_sum (s:=range N) (fun i _ => term i)
  rw [sum_sub_distrib,← mul_sum,sumlog,sum_const,card_range,nsmul_eq_mul] at lower
  have st := Stirling.le_log_factorial_stirling hN.ne'
  have piB : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have A1 : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast hN)
  have A2 := log_nonneg piB
  unfold mass
  linarith

theorem mass_partition (A N K : ℕ) :
    mass A N ≤ (∑ i ∈ range N, smallWeight (A+i) K) +
      ((largeInputs A N K).card:ℝ)*log (nearValue (A+N)) := by
  classical
  let B := log (nearValue (A+N))
  have point (i : ℕ) (h : i ∈ range N) : log (nearValue (A+i)) ≤ smallWeight (A+i) K +
      (if hasLarge (A+i) K then B else 0) := by
    by_cases large : hasLarge (A+i) K
    · rw [if_pos large]
      have pos : 0 ≤ smallWeight (A+i) K := sum_nonneg fun p _ => weight_nonneg _ _
      have incr : nearValue (A+i) ≤ nearValue (A+N) := by unfold nearValue; gcongr; exact (mem_range.mp h).le
      have mono : log (nearValue (A+i)) ≤ B := log_le_log (by simpa [nearValue] using
        (show (0:ℝ)<((A+i:ℕ):ℝ)^2+1 by positivity)) (by exact_mod_cast incr)
      linarith
    · rw [if_neg large,add_zero,log_value]
      exact sum_le_sum_of_subset_of_nonneg (t := Nat.primesLE K) (by
        intro p hp
        exact Nat.mem_primesLE.mpr ⟨le_of_not_gt (fun gt => large ⟨p,hp,gt⟩),Nat.prime_of_mem_primeFactors hp⟩)
        (fun p _ _ => weight_nonneg _ _)
  have h := sum_le_sum point
  rw [sum_add_distrib] at h
  have const : ∑ i ∈ range N, (if hasLarge (A+i) K then B else 0) =
      ((largeInputs A N K).card:ℝ)*B := by rw [← sum_filter]; simp [largeInputs]
  simpa only [mass,const,B] using h

#print axioms PrimesAndPerfectSquares.PrimitiveFactors.mass_lower
#print axioms PrimesAndPerfectSquares.PrimitiveFactors.mass_partition

end PrimesAndPerfectSquares.PrimitiveFactors
