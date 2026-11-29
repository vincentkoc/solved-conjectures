import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

/-! A uniform polynomial height bound for specializations of an integral
coefficient certificate at bounded integers. -/
namespace Erdos478.ProgressionErasures
open MvPolynomial

theorem polynomial_height {I : Type*} (P : MvPolynomial I ℤ) :
    ∃ C n : ℕ, ∀ (H : ℕ) (x : I → ℤ), (∀ i,(x i).natAbs≤H) →
      ((eval x) P).natAbs ≤ C*(H+1)^n := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨a.natAbs,0,by simp⟩
  | add P Q ih jh =>
    obtain ⟨C,n,first⟩ := ih
    obtain ⟨D,m,second⟩ := jh
    refine ⟨C+D,max n m,?_⟩
    intro H x bound
    rw [map_add,Nat.add_mul]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add
      ((first H x bound).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left ..))))
      ((second H x bound).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right ..)))))
  | mul_X P i ih =>
    obtain ⟨C,n,first⟩ := ih
    refine ⟨C,n+1,?_⟩
    intro H x bound
    rw [map_mul,eval_X,Int.natAbs_mul,pow_succ,←Nat.mul_assoc]
    exact Nat.mul_le_mul (first H x bound) ((bound i).trans (Nat.le_succ _))

#print axioms polynomial_height
end Erdos478.ProgressionErasures
