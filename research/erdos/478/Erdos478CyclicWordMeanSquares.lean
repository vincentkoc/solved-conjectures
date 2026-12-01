import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A finite shift-average estimate on a prime cycle. If all short
off-diagonal correlations are small, the mean has small absolute value. -/
namespace Erdos478.FactorialSignWords
open Finset
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

def blockSum (f : ZMod p → ℤ) (H : ℕ) (x : ZMod p) := ∑ i∈range H,f (x+i)
def shiftedSum (f : ZMod p → ℤ) (a b : ℕ) := ∑ x,f (x+a)*f (x+b)

theorem shifted_positive (f : ZMod p → ℤ) {a b : ℕ} (le : a≤b) :
    shiftedSum f a b=∑ x,f x*f (x+(b-a:ℕ)) := by
  let g := fun x : ZMod p ↦ f x*f (x+(b-a:ℕ))
  have eq := Equiv.sum_comp (Equiv.addRight (a:ZMod p)) g
  change (∑ x,g (x+a))=_ at eq
  have cast : (a:ZMod p)+(b-a:ℕ)=b := by rw [←Nat.cast_add,Nat.add_sub_of_le le]
  simpa only [shiftedSum,g,add_assoc,cast] using eq

theorem shifted_comm (f : ZMod p → ℤ) (a b : ℕ) : shiftedSum f a b=shiftedSum f b a :=
  sum_congr rfl (fun _ _ ↦ mul_comm ..)

theorem shifted_diag (f : ZMod p → ℤ) (unit : ∀ x,f x^2=1) (a : ℕ) : shiftedSum f a a=p := by
  simp [shiftedSum,←pow_two,unit,ZMod.card]

theorem block_total (f : ZMod p → ℤ) (H : ℕ) : (∑ x,blockSum f H x)=H*∑ x,f x := by
  rw [show (∑ x,blockSum f H x)=∑ i∈range H,∑ x,f (x+i) from sum_comm]
  have same (i : ℕ) : (∑ x,f (x+i))=∑ x,f x := Equiv.sum_comp (Equiv.addRight (i:ZMod p)) f
  simp only [same,sum_const,card_range,nsmul_eq_mul]

theorem block_second (f : ZMod p → ℤ) (H : ℕ) :
    (∑ x,(blockSum f H x)^2)=∑ i∈range H,∑ j∈range H,shiftedSum f i j := by
  have expand (x : ZMod p) : (blockSum f H x)^2=∑ i∈range H,∑ j∈range H,f (x+i)*f (x+j) := by
    rw [blockSum,pow_two,sum_mul]
    exact sum_congr rfl fun _ _ ↦ mul_sum ..
  simp only [expand,shiftedSum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ ↦ sum_comm)

theorem block_variance_bound (f : ZMod p → ℤ) (unit : ∀ x,f x^2=1) (H J : ℕ)
    (off : ∀ a∈range H,∀ b∈range H,a≠b → (J:ℤ)*shiftedSum f a b≤p) :
    (J:ℤ)*(∑ x,(blockSum f H x)^2)≤((J:ℤ)*H+H^2)*p := by
  have cell (a : ℕ) (ha : a∈range H) (b : ℕ) (hb : b∈range H) :
      (J:ℤ)*shiftedSum f a b≤(if a=b then (J:ℤ)*p else 0)+p := by
    by_cases eq : a=b
    · subst b
      rw [shifted_diag f unit,if_pos rfl]
      exact le_add_of_nonneg_right (by positivity)
    · simpa only [if_neg eq,zero_add] using off a ha b hb eq
  rw [block_second,mul_sum]
  calc
    _ = ∑ a∈range H,∑ b∈range H,(J:ℤ)*shiftedSum f a b := sum_congr rfl (fun _ _ ↦ mul_sum ..)
    _ ≤ ∑ a∈range H,∑ b∈range H,((if a=b then (J:ℤ)*p else 0)+p) :=
      sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ cell a ha b hb
    _ = _ := by
      simp only [sum_add_distrib,sum_ite_eq,card_range,sum_const,nsmul_eq_mul]
      rw [sum_congr rfl (fun a ha ↦ if_pos ha)]
      simp only [sum_const,card_range,nsmul_eq_mul]
      ring

theorem mean_square_bound (f : ZMod p → ℤ) (unit : ∀ x,f x^2=1) (H J : ℕ)
    (off : ∀ a∈range H,∀ b∈range H,a≠b → (J:ℤ)*shiftedSum f a b≤p) :
    (J:ℤ)*((H:ℤ)*∑ x,f x)^2≤((J:ℤ)*H+H^2)*(p:ℤ)^2 := by
  have cs := sum_mul_sq_le_sq_mul_sq (R:=ℤ) (univ : Finset (ZMod p)) (fun _ ↦ 1) (blockSum f H)
  simp only [one_mul,one_pow,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,block_total] at cs
  have var := block_variance_bound f unit H J off
  calc
    _ ≤ (J:ℤ)*(p*(∑ x,(blockSum f H x)^2)) := mul_le_mul_of_nonneg_left cs (by positivity)
    _ = (p:ℤ)*((J:ℤ)*(∑ x,(blockSum f H x)^2)) := by ring
    _ ≤ (p:ℤ)*(((J:ℤ)*H+H^2)*p) := mul_le_mul_of_nonneg_left var (by positivity)
    _ = _ := by ring

end Erdos478.FactorialSignWords

#print axioms Erdos478.FactorialSignWords.blockSum
#print axioms Erdos478.FactorialSignWords.shiftedSum
#print axioms Erdos478.FactorialSignWords.shifted_positive
#print axioms Erdos478.FactorialSignWords.shifted_comm
#print axioms Erdos478.FactorialSignWords.shifted_diag
#print axioms Erdos478.FactorialSignWords.block_total
#print axioms Erdos478.FactorialSignWords.block_second
#print axioms Erdos478.FactorialSignWords.block_variance_bound
#print axioms Erdos478.FactorialSignWords.mean_square_bound
