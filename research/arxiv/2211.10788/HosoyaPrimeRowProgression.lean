import HosoyaDeterminantRowDivisors
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! A reduced progression of nontrivial rows can also force a proper
factor in the primary paper's Lucas–Fibonacci column. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Nat

theorem upper_shift_eight (n : ℕ) : lucasFibonacciSum (n+8) ≡ 6*lucasFibonacciSum n [MOD 7] := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n a b =>
    rw [show n+2+8=(n+8)+2 by omega,lucas_fibonacci_sum_recurrence,lucas_fibonacci_sum_recurrence n,mul_add]
    exact b.add a

theorem third_multiple_seven {r : ℕ} (res : r ≡ 23 [MOD 24]) (large : 8≤r) :
    7∣cell 2 (r-3) ∧ 7<cell 2 (r-3) := by
  rw [third_column]
  have eight := res.of_dvd (by decide : 8∣24)
  change r%8=23%8 at eight
  have eq : r-3=8*(r/8)+4 := by omega
  have family (k : ℕ) : 7∣lucasFibonacciSum (8*k+4) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 8*(k+1)+4=(8*k+4)+8 by omega,←Nat.modEq_zero_iff_dvd]
      exact (upper_shift_eight _).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right ih _))
  refine ⟨eq ▸ family _,?_⟩
  unfold lucasFibonacciSum
  have f := Nat.fib_mono (show 5≤r-3 by omega)
  have z : Nat.fib 5=5 := by decide
  omega

theorem reduced_row_class {Q : ℕ} (qp : 0<Q) (cop : Nat.Coprime 24 Q) :
    ∃ a : ℕ, a.Coprime (24*Q) ∧ ∀ r : ℕ, r ≡ a [MOD 24*Q] →
      r ≡ 23 [MOD 24] ∧ Q∣r+2 := by
  let c := Nat.chineseRemainder cop 23 (2*Q-2)
  have add (r : ℕ) (h : r ≡ 2*Q-2 [MOD Q]) : Q∣r+2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have add := h.add_right 2
    rw [Nat.sub_add_cancel (by omega)] at add
    exact add.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left Q 2))
  have cc : c.val.Coprime 24 := c.property.1.gcd_eq.trans (by decide : Nat.gcd 23 24=1)
  have dc := add c.val c.property.2
  have cq : c.val.Coprime Q := Nat.eq_one_of_dvd_coprimes
    (cop.symm.of_dvd_right (by decide : 2∣24)) (Nat.gcd_dvd_right ..)
    ((Nat.dvd_add_right (Nat.gcd_dvd_left c.val Q)).mp ((Nat.gcd_dvd_right c.val Q).trans dc))
  refine ⟨c.val,cc.mul_right cq,fun r h => ?_⟩
  exact ⟨(h.of_dvd (dvd_mul_right ..)).trans c.property.1,
    add _ ((h.of_dvd (dvd_mul_left ..)).trans c.property.2)⟩

#print axioms third_multiple_seven
#print axioms reduced_row_class
end Arxiv.«2211.10788».DeterminantRows
