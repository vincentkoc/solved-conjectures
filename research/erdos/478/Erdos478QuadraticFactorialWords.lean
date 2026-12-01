import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-! The autocorrelation at a positive lag turns each factorial sign
into a product of Legendre symbols of consecutive linear factors. -/
namespace Erdos478.FactorialSignWords
open Finset Polynomial
open scoped BigOperators Classical
variable (p : ℕ) [Fact p.Prime]

def facSign (n : ℕ) := quadraticChar (ZMod p) (n.factorial : ZMod p)
def word (S : Finset ℕ) (x : ZMod p) := ∏ i∈S,facSign p ((x+(i:ZMod p)).val)

theorem factorial_unit {n : ℕ} (hn : n<p) : (n.factorial : ZMod p)≠0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h ↦ hn.not_ge ((Fact.out : p.Prime).dvd_factorial.mp h)

theorem facSign_sq {n : ℕ} (hn : n<p) : facSign p n ^ 2=1 :=
  quadraticChar_sq_one (factorial_unit p hn)

theorem word_sq (S : Finset ℕ) (x : ZMod p) : word p S x ^ 2=1 := by
  rw [word,←prod_pow]
  exact prod_eq_one fun i _ ↦ facSign_sq p (ZMod.val_lt _)

theorem abs_word (S : Finset ℕ) (x : ZMod p) : |word p S x|=1 := by
  have h := word_sq p S x
  nlinarith [sq_abs (word p S x),abs_nonneg (word p S x)]

theorem factorial_steps {n : ℕ} (hn : n<p) (h : ℕ) :
    facSign p n * facSign p (n+h)=∏ j∈range h,quadraticChar (ZMod p) ((n+j+1 : ℕ):ZMod p) := by
  induction h with
  | zero => simpa only [Nat.add_zero,range_zero,prod_empty,←pow_two] using facSign_sq p hn
  | succ h ih =>
    rw [prod_range_succ,←ih,Nat.add_succ]
    simp only [facSign,Nat.factorial_succ,Nat.cast_mul,map_mul]
    ring

theorem word_steps (S : Finset ℕ) (n h : ℕ) (room : ∀ i∈S,n+i+h<p) :
    word p S (n:ZMod p)*word p S ((n+h:ℕ):ZMod p)=
      ∏ i∈S,∏ j∈range h,quadraticChar (ZMod p) ((n+i+j+1:ℕ):ZMod p) := by
  rw [word,word,←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have lt := room i hi
  rw [←Nat.cast_add,←Nat.cast_add,ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega),
    Nat.add_right_comm n h i]
  exact factorial_steps p (by omega) h

end Erdos478.FactorialSignWords

#print axioms Erdos478.FactorialSignWords.facSign
#print axioms Erdos478.FactorialSignWords.word
#print axioms Erdos478.FactorialSignWords.factorial_unit
#print axioms Erdos478.FactorialSignWords.facSign_sq
#print axioms Erdos478.FactorialSignWords.word_sq
#print axioms Erdos478.FactorialSignWords.abs_word
#print axioms Erdos478.FactorialSignWords.factorial_steps
#print axioms Erdos478.FactorialSignWords.word_steps
