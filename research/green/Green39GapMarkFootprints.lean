import Mathlib.Data.Int.Interval

/-! # The overlap of two empty windows with occupied anchors -/

open Finset

namespace Green39GapMarkFootprints

/-- An occupied anchor rules out the other sites of its prescribed interval. -/
def vacant (x : ℤ) (l r : ℕ) : Finset ℤ :=
  (Icc (x-l) (x+r)).erase x

theorem size (x : ℤ) (l r : ℕ) : (vacant x l r).card = l+r := by
  have h : x ∈ Icc (x-(l:ℤ)) (x+r) := mem_Icc.mpr (by omega)
  rw [vacant, card_erase_of_mem h, Int.card_Icc]
  omega

theorem shared_anchor (x : ℤ) (a b c e : ℕ) :
    ((vacant x c e) \ (vacant x a b)).card = (c-a)+(e-b) := by
  have meet : vacant x a b ∩ vacant x c e = vacant x (min a c) (min b e) := by
    ext y
    simp only [vacant, mem_inter, mem_erase, mem_Icc, ne_eq]
    omega
  rw [card_sdiff, meet, size, size]
  omega

/-- If neither anchor forbids the other one, only the facing ends can overlap. -/
theorem facing (x : ℤ) (a b c e h : ℕ) (left : b<h) (right : c<h) :
    ((vacant x a b) ∩ (vacant (x+h) c e)).card = b+c+1-h := by
  have eq : vacant x a b ∩ vacant (x+h) c e = Icc (x+h-c) (x+b) := by
    ext y
    simp only [vacant, mem_inter, mem_erase, mem_Icc, ne_eq]
    omega
  rw [eq, Int.card_Icc]
  omega

theorem compatible_loss (x : ℤ) (a b c e h : ℕ) (left : b<h) (right : c<h) :
    ((vacant (x+h) c e) \ (vacant x a b)).card = c+e-(b+c+1-h) := by
  rw [card_sdiff, facing x a b c e h left right, size]

#print axioms size
#print axioms shared_anchor
#print axioms facing
#print axioms compatible_loss

end Green39GapMarkFootprints
