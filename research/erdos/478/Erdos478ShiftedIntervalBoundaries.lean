import Erdos478LocalWordBlocks

/-! Moving the start by h changes a length-L interval sum by two
length-h boundary sums, also when the interval wraps around the prime cycle. -/
namespace Erdos478.LocalSignWindows
open Finset FactorialSignWords
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

theorem split_block (f : ZMod p → ℤ) (L h : ℕ) (x : ZMod p) :
    blockSum f (L+h) x=blockSum f L x+blockSum f h (x+L) := by
  simp only [blockSum,sum_range_add,Nat.cast_add,add_assoc]

theorem block_absolute (f : ZMod p → ℤ) (unit : ∀ x,f x^2=1) (L : ℕ) (x : ZMod p) :
    |blockSum f L x|≤L := by
  have small (y : ZMod p) : |f y|=1 := by
    rcases sq_eq_one_iff.mp (unit y) with h|h <;> simp [h]
  apply (abs_sum_le_sum_abs ..).trans
  simp [small]

theorem shifted_window_difference (f : ZMod p → ℤ) (unit : ∀ x,f x^2=1) (L h : ℕ) (x : ZMod p) :
    |blockSum f L x-blockSum f L (x+h)|≤2*(h:ℤ) := by
  have eq : blockSum f L x-blockSum f L (x+h)=blockSum f h x-blockSum f h (x+L) := by
    have a := split_block f L h x
    have b := split_block f h L x
    rw [Nat.add_comm h L] at b
    linarith
  rw [eq]
  have a := block_absolute f unit h x
  have b := block_absolute f unit h (x+L)
  exact (abs_sub _ _).trans (by linarith)

theorem local_average_identity (f : ZMod p → ℤ) (L H : ℕ) (x : ZMod p) :
    blockSum (blockSum f H) L x=∑ h∈range H,blockSum f L (x+h) := by
  simp only [blockSum]
  rw [sum_comm]
  exact sum_congr rfl (fun h _ ↦ sum_congr rfl (fun i _ ↦ by rw [add_right_comm]))

theorem window_averaging_error (f : ZMod p → ℤ) (unit : ∀ x,f x^2=1) (L H : ℕ) (x : ZMod p) :
    |(H:ℤ)*blockSum f L x-blockSum (blockSum f H) L x|≤2*(H:ℤ)^2 := by
  rw [local_average_identity]
  have expand : (H:ℤ)*blockSum f L x=(∑ _h∈range H,blockSum f L x) := by simp
  rw [expand,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have bound (h : ℕ) (hh : h∈range H) : |blockSum f L x-blockSum f L (x+h)|≤2*(H:ℤ) :=
    (shifted_window_difference f unit L h x).trans (by exact_mod_cast Nat.mul_le_mul_left 2 (mem_range.mp hh).le)
  have upper := sum_le_sum bound
  simpa only [sum_const,card_range,nsmul_eq_mul] using upper.trans_eq (by simp;ring)

end Erdos478.LocalSignWindows

#print axioms Erdos478.LocalSignWindows.split_block
#print axioms Erdos478.LocalSignWindows.block_absolute
#print axioms Erdos478.LocalSignWindows.shifted_window_difference
#print axioms Erdos478.LocalSignWindows.local_average_identity
#print axioms Erdos478.LocalSignWindows.window_averaging_error
