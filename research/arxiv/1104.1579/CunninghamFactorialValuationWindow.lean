import CunninghamPrimitiveFactorialPart
import Mathlib.Data.Nat.Digits.Lemmas

/-! Digit sums bound the error in the valuation of every factorial
up to the common cutoff, uniformly in the prime. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset
noncomputable section

theorem valuation_window {k m p : ℕ} (hp : p.Prime) (hm : m≤k) :
    (m.factorial.factorization p : ℝ) ≤ (m:ℝ)/(p-1) ∧
    (m:ℝ)/(p-1) ≤ m.factorial.factorization p + (Nat.log 2 k+1 : ℕ) := by
  have sumle : (p.digits m).sum ≤ m := by
    simpa only [Nat.ofDigits_digits] using Nat.sum_le_ofDigits (p:=p) (p.digits m) hp.one_lt.le
  have id := Nat.sub_one_mul_factorization_factorial (n:=m) hp
  have eq : (p-1)*m.factorial.factorization p+(p.digits m).sum=m := by omega
  have len : (p.digits m).length ≤ Nat.log 2 k+1 := by
    by_cases z : m=0
    · simp [z]
    rw [Nat.length_digits p m hp.one_lt z]
    exact Nat.add_le_add_right ((Nat.log_anti_left (by decide) hp.two_le).trans
      (Nat.log_mono_right hm)) 1
  have ds : (p.digits m).sum ≤ (Nat.log 2 k+1)*(p-1) := by
    have b := List.sum_le_card_nsmul (p.digits m) (p-1)
      (fun x hx => Nat.le_sub_one_of_lt (Nat.digits_lt_base hp.one_lt hx))
    simpa [nsmul_eq_mul] using b.trans (Nat.mul_le_mul_right (p-1) len)
  have pos : (0:ℝ)<p-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have low : m.factorial.factorization p*(p-1) ≤ m := by
    rw [Nat.mul_comm];omega
  have high : m≤(m.factorial.factorization p+(Nat.log 2 k+1))*(p-1) := by
    rw [Nat.add_mul,Nat.mul_comm (m.factorial.factorization p)];omega
  have pred : ((p-1:ℕ):ℝ)=(p:ℝ)-1 := by simp [Nat.cast_sub hp.one_lt.le]
  rw [le_div_iff₀ pos,div_le_iff₀ pos,←pred]
  constructor
  · exact_mod_cast low
  · exact_mod_cast high

#print axioms valuation_window
end
end CunninghamChain.PairedFixedDivisor
