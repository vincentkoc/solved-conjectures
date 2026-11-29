import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic

/-! # Integer coordinates for the two ends of the factorial sequence -/
namespace Erdos478.EndWindows
open Finset

abbrev Label := Bool × ℕ

def size (m : ℕ) : ℕ := (m+1).factorial
def sign (m : ℕ) : ℤ := if m=0 then -1 else (-1)^m

def num (x : Label) : ℤ := if x.1 then sign x.2 else (size x.2:ℤ)
def den (x : Label) : ℕ := if x.1 then size x.2 else 1
def depth (x : Label) := x.2+1
def det (x y : Label) : ℤ := num x * (den y:ℤ) - num y * (den x:ℤ)
def marks (H : ℕ) : Finset Label := univ ×ˢ range H

theorem marks_card (H : ℕ) : (marks H).card=2*H := by simp [marks]
theorem mem_marks {H : ℕ} {x : Label} : x∈marks H ↔ depth x≤H := by simp only [marks,mem_product,mem_univ,true_and,mem_range,depth];omega

theorem size_injective : Function.Injective size := by
  have s : StrictMono size := fun i j h => Nat.factorial_lt_of_lt (Nat.succ_pos i) (Nat.succ_lt_succ h)
  exact s.injective

theorem sign_abs (m : ℕ) : (sign m).natAbs=1 := by
  by_cases h : m=0
  · simp [sign,h]
  · simp [sign,h]

private theorem mixed_ne (i j : ℕ) : (size i:ℤ)*size j≠sign j := by
  intro e
  have ab := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_natCast,sign_abs] at ab
  have both : size i=1 ∧ size j=1 := by simpa using ab
  have hi : i=0 := size_injective (both.1.trans (by decide : 1=size 0))
  have hj : j=0 := size_injective (both.2.trans (by decide : 1=size 0))
  subst i;subst j
  norm_num [size,sign] at e

/-- Removing the duplicate 1 leaves distinct projective points over the rationals. -/
theorem det_ne {x y : Label} (h : x≠y) : det x y≠0 := by
  rintro e
  have c := sub_eq_zero.mp e
  obtain ⟨b,i⟩ := x
  obtain ⟨a,j⟩ := y
  cases b <;> cases a
  · simp only [num,den,Bool.false_eq_true,if_false,Nat.cast_one,mul_one] at c
    exact h (Prod.ext rfl (size_injective (by exact_mod_cast c)))
  · simp only [num,den,Bool.false_eq_true,if_false,if_true,Nat.cast_one,mul_one] at c
    exact mixed_ne i j c
  · simp only [num,den,Bool.false_eq_true,if_false,if_true,Nat.cast_one,mul_one] at c
    exact mixed_ne j i c.symm
  · have v := congrArg Int.natAbs c
    simp only [num,den,if_true,Int.natAbs_mul,sign_abs,Int.natAbs_natCast,one_mul] at v
    exact h (Prod.ext rfl (size_injective v.symm))

#print axioms marks_card
#print axioms mem_marks
#print axioms size_injective
#print axioms sign_abs
#print axioms det_ne
end Erdos478.EndWindows
