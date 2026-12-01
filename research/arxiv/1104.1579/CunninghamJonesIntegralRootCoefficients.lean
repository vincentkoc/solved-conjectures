import Mathlib

/-! Integral coefficients for the square root at infinity of a monic polynomial congruent to a monomial modulo four. -/
namespace CunninghamChain.JonesEffectiveSquareGaps
open Finset
noncomputable section

def correction (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  a n - ∑ j : Fin n, correction a j.val * correction a (n-1-j.val)
termination_by n
decreasing_by all_goals have h := j.isLt; omega

theorem correction_bound {a : ℕ → ℤ} {B m : ℕ} (big : m+1≤B)
    (coeff : ∀ n < m, (a n).natAbs ≤ B^(n+1)) :
    ∀ n < m, (correction a n).natAbs ≤ B^(2*n+1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro low
    by_cases zero : n=0
    · subst n
      rw [correction]
      simpa using coeff 0 low
    let term (i : Fin n) := correction a i.val * correction a (n-1-i.val)
    have prod (i : Fin n) : (term i).natAbs≤B^(2*n) := by
      have cap := i.isLt
      have rev : n-1-i.val<n := by omega
      have eq : 2*i.val+1+(2*(n-1-i.val)+1)=2*n := by omega
      have mul := Nat.mul_le_mul (ih _ cap (by omega)) (ih _ rev (by omega))
      rw [←pow_add,eq] at mul
      simpa only [term,Int.natAbs_mul] using mul
    have sum : (∑ i : Fin n,term i).natAbs≤n*B^(2*n) := by
      apply (Int.natAbs_sum_le ..).trans
      have h := sum_le_sum (s:=univ) (fun (i : Fin n) _ => prod i)
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using h
    have one : 0<B := by omega
    have init := (coeff n low).trans (Nat.pow_le_pow_right one (show n+1≤2*n by omega))
    rw [correction,sub_eq_add_neg]
    apply (Int.natAbs_add_le ..).trans
    change (a n).natAbs+(-(∑ i : Fin n,term i)).natAbs≤_
    rw [Int.natAbs_neg,pow_succ]
    exact (Nat.add_le_add init sum).trans (by
      rw [Nat.add_comm,←Nat.succ_mul,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega))

#print axioms correction_bound
end
end CunninghamChain.JonesEffectiveSquareGaps
