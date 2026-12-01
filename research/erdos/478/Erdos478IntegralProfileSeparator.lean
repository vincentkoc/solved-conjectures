import Erdos478ShortProfileChebyshev
import Erdos478UpperProfileFactors

/-! A low-degree polynomial isolates one support atom from the small
points and vanishes exactly on the exceptional large points. -/
namespace Erdos478.ProfileRecovery
open Finset Polynomial
open scoped Classical

theorem isolate_first (S : Finset ℕ) (a s b : ℕ) (pos : 0<s) :
    let H := S.filter (fun j ↦ a+s^2<j)
    ∃ P : ℝ[X],P.natDegree≤H.card+2*s*b ∧ P.eval (a:ℝ)=1 ∧
      ∀ j∈S,a<j → |P.eval (j:ℝ)|≤(1/2:ℝ)^b := by
  let H := S.filter (fun j ↦ a+s^2<j)
  let P := upperFactors H a * (profileKernel s a)^b
  have bound : P.natDegree≤H.card+2*s*b := (natDegree_mul_le (p:=upperFactors H a) (q:=(profileKernel s a)^b)).trans
    (Nat.add_le_add (upper_degree H a) (by rw [natDegree_pow,Nat.mul_comm b]; exact Nat.mul_le_mul_right _ (kernel_degree s a)))
  refine ⟨P,?_,?_,?_⟩
  · exact bound
  · simp only [P,eval_mul,eval_pow,kernel_value,one_pow,mul_one]
    exact upper_value H a (fun j h ↦ by have hj := (mem_filter.mp h).2;omega)
  · intro j hj next
    by_cases big : a+s^2<j
    · have h : j∈H := mem_filter.mpr ⟨hj,big⟩
      simp only [P,eval_mul,upper_zero h,zero_mul,abs_zero]
      positivity
    have small : j≤a+s^2 := by omega
    have top := upper_nonexpanding H next.le (fun k hk ↦ by have cut := (mem_filter.mp hk).2;omega)
    have core := kernel_contracts pos next small
    simp only [P,eval_mul,eval_pow,abs_mul,abs_pow]
    simpa only [one_mul] using mul_le_mul top (pow_le_pow_left₀ (abs_nonneg _) core b)
      (pow_nonneg (abs_nonneg _) _) zero_le_one

theorem integral_atom_detected (S : Finset ℕ) (w : ℕ → ℤ) {a h : ℕ} (member : a∈S)
    (first : ∀ j∈S,j<a → w j=0) (nonzero : w a≠0) (P : ℝ[X]) (one : P.eval (a:ℝ)=1)
    (small : ∀ j∈S,a<j → |P.eval (j:ℝ)|≤(1/2:ℝ)^h)
    (budget : ∑ j∈S, |(w j:ℝ)| < 2^h) : ∑ j∈S,(w j:ℝ)*P.eval (j:ℝ)≠0 := by
  let g (j : ℕ) := (w j:ℝ)*P.eval (j:ℝ)
  intro zero
  have split := sum_erase_add S g member
  have cancel : ∑ j∈S.erase a,g j= -(w a:ℝ) := by
    change ∑ j∈S,g j=0 at zero
    rw [zero] at split
    simp only [g,one,mul_one] at split
    linarith
  have others (j : ℕ) (hj : j∈S.erase a) : |g j|≤ |(w j:ℝ)| * (1/2:ℝ)^h := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    rcases lt_or_gt_of_ne ne with lt|lt
    · simp [g,first j mem lt]
    · simpa only [g,abs_mul] using mul_le_mul_of_nonneg_left (small j mem lt) (abs_nonneg (w j:ℝ))
  have lower : 1≤ |(w a:ℝ)| := by
    have hn : (0:ℤ)< |w a| := abs_pos.mpr nonzero
    exact_mod_cast (show (1:ℤ)≤ |w a| by omega)
  have bound : |(w a:ℝ)| ≤ (∑ j∈S,|(w j:ℝ)|)*(1/2:ℝ)^h := calc
    _ = |∑ j∈S.erase a,g j| := by rw [cancel,abs_neg]
    _ ≤ ∑ j∈S.erase a,|g j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j∈S.erase a,|(w j:ℝ)| * (1/2:ℝ)^h := sum_le_sum others
    _ ≤ ∑ j∈S,|(w j:ℝ)| * (1/2:ℝ)^h := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros;positivity)
    _ = _ := (sum_mul ..).symm
  have strict := mul_lt_mul_of_pos_right budget (by positivity : 0<(1/2:ℝ)^h)
  have unit : (2:ℝ)^h*(1/2:ℝ)^h=1 := by rw [←mul_pow];norm_num
  linarith

end Erdos478.ProfileRecovery

#print axioms Erdos478.ProfileRecovery.isolate_first
#print axioms Erdos478.ProfileRecovery.integral_atom_detected
