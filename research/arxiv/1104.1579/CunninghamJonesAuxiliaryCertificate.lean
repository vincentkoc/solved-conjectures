import Mathlib

/-! A coefficient certificate for the first twelve factors of Euler's product. -/
namespace CunninghamChain.JonesAuxiliary
open Finset
noncomputable section

private def horner (z : ℂ) : List ℤ → ℂ
  | [] => 0
  | a :: l => a + z * horner z l

private def addCoeffs : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a :: l, b :: s => (a+b) :: addCoeffs l s

private theorem horner_add (z : ℂ) (l s : List ℤ) :
    horner z (addCoeffs l s) = horner z l + horner z s := by
  induction l generalizing s with
  | nil => simp [addCoeffs,horner]
  | cons a l ih =>
    cases s with
    | nil => simp [addCoeffs,horner]
    | cons b s => simp [addCoeffs,horner,ih]; ring

private theorem horner_neg (z : ℂ) (l : List ℤ) :
    horner z (l.map Neg.neg) = -horner z l := by
  induction l with
  | nil => simp [horner]
  | cons a l ih => simp [horner,ih]; ring

private theorem horner_shift (z : ℂ) (n : ℕ) (l : List ℤ) :
    horner z (List.replicate n 0 ++ l) = z^n * horner z l := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,horner,ih,pow_succ]; ring

private def differenceCoeffs : ℕ → List ℤ
  | 0 => [1]
  | n+1 =>
    let c := differenceCoeffs n
    addCoeffs c (List.replicate (n+1) 0 ++ c.map Neg.neg)

private theorem horner_differences (z : ℂ) (n : ℕ) :
    horner z (differenceCoeffs n) = ∏ k ∈ range n, (1-z^(k+1)) := by
  induction n with
  | zero => simp [differenceCoeffs,horner]
  | succ n ih =>
    rw [differenceCoeffs,horner_add,horner_shift,horner_neg,ih,prod_range_succ]
    ring

private theorem horner_bound (z : ℂ) (hz : 1 ≤ ‖z‖) (l : List ℤ) :
    ‖horner z l‖ ≤ ((l.map Int.natAbs).sum : ℝ) * ‖z‖^l.length := by
  induction l with
  | nil => simp [horner]
  | cons a l ih =>
    have h : ‖(a:ℂ)‖ ≤ (a.natAbs:ℝ) * ‖z‖^(l.length+1) := by
      rw [Complex.norm_intCast,← Int.cast_abs,← Nat.cast_natAbs]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz)
    calc
      ‖horner z (a::l)‖ ≤ ‖(a:ℂ)‖ + ‖z‖ * ‖horner z l‖ := by
        simpa only [horner,norm_mul] using norm_add_le (a:ℂ) (z*horner z l)
      _ ≤ _ := by
        have hn := add_le_add h (mul_le_mul_of_nonneg_left ih (norm_nonneg z))
        simpa only [List.map_cons,List.sum_cons,Nat.cast_add,List.length_cons,pow_succ,
          add_mul,mul_assoc,mul_comm,mul_left_comm] using hn

theorem difference_norm (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ‖∏ k ∈ range 12, (1-z^(k+1))‖ ≤ 72 * ‖z‖^79 := by
  have cert : ((differenceCoeffs 12).map Int.natAbs).sum = 72 ∧
      (differenceCoeffs 12).length = 79 := by decide +kernel
  simpa only [horner_differences,cert.1,cert.2,Nat.cast_ofNat] using
    horner_bound z hz (differenceCoeffs 12)

#print axioms difference_norm
open Polynomial
open scoped Polynomial

/-- Product of the twelve geometric sums of lengths 1 through 12. -/
noncomputable def auxiliary : ℤ[X] :=
  ∏ k ∈ range 12, ∑ i ∈ range (k+1), (X:ℤ[X])^i

theorem auxiliary_eval (z : ℂ) :
    (auxiliary.map (Int.castRingHom ℂ)).eval z =
      ∏ k ∈ range 12, ∑ i ∈ range (k+1), z^i := by
  simp [auxiliary,Polynomial.map_prod,Polynomial.map_sum,eval_prod,eval_finsetSum]

theorem difference_identity (z : ℂ) :
    (1-z)^12 * (auxiliary.map (Int.castRingHom ℂ)).eval z =
      ∏ k ∈ range 12, (1-z^(k+1)) := by
  have one (k : ℕ) : (1-z)*(∑ i∈range (k+1),z^i)=1-z^(k+1) := by
    have h := geom_sum_mul z (k+1)
    linear_combination -h
  rw [auxiliary_eval]
  simp_rw [← one,prod_mul_distrib,prod_const,card_range]

theorem auxiliary_norm (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ‖(auxiliary.map (Int.castRingHom ℂ)).eval z‖ ≤ 479001600 * ‖z‖^66 := by
  have term (k : ℕ) : ‖∑ i ∈ range (k+1), z^i‖ ≤ (k+1:ℕ)*‖z‖^k := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ range (k+1), ‖z^i‖ ≤ ∑ _i ∈ range (k+1), ‖z‖^k := by
          apply sum_le_sum; intro i hi
          rw [norm_pow]
          exact pow_le_pow_right₀ hz (by simpa using mem_range.mp hi)
         _ = _ := by simp
  rw [auxiliary_eval,norm_prod]
  refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => term k)).trans_eq ?_
  rw [prod_mul_distrib,prod_pow_eq_pow_sum]
  norm_num [prod_range_succ,sum_range_succ]

theorem auxiliary_eval_ne_zero {z : ℂ} (hz : 1 < ‖z‖) :
    (auxiliary.map (Int.castRingHom ℂ)).eval z ≠ 0 := by
  intro h
  have eq := difference_identity z
  rw [h,mul_zero] at eq
  apply (Finset.prod_ne_zero_iff.mpr (fun k (_ : k ∈ range 12) => ?_)) eq.symm
  apply sub_ne_zero.mpr
  intro he
  have hn := congrArg norm he
  rw [norm_one,norm_pow] at hn
  exact (ne_of_lt (one_lt_pow₀ hz (by omega : k+1 ≠ 0))) hn

#print axioms difference_identity
#print axioms auxiliary_norm
#print axioms auxiliary_eval_ne_zero
end
end CunninghamChain.JonesAuxiliary
