import Mathlib

/-! # Strict improvement under a two-column exchange -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51FoldedBalance

theorem exchange_quadratic {a b x y : ℕ} (ha : b<a) (hx : y<x) :
    (a+y)^2+(b+x)^2<(a+x)^2+(b+y)^2 := by
  have pos := Nat.mul_pos (Nat.sub_pos_of_lt ha) (Nat.sub_pos_of_lt hx)
  have eb := Nat.sub_add_cancel ha.le
  have ey := Nat.sub_add_cancel hx.le
  rcases Nat.exists_eq_add_of_le ha.le with ⟨h,eq⟩
  rcases Nat.exists_eq_add_of_le hx.le with ⟨k,hk⟩
  rw [eq,hk]
  have ph : 0<h := by omega
  have pk : 0<k := by omega
  nlinarith only [Nat.mul_pos ph pk]

theorem sum_swap {I : Type*} [Fintype I] [DecidableEq I] (f g : I → ℕ) {i j : I} (ne : i≠j)
    (other : ∀ k, k≠i → k≠j → f k=g k) (drop : f i+f j<g i+g j) : ∑ k,f k<∑ k,g k := by
  let R := (univ.erase i).erase j
  have eq : ∑ k∈R,f k=∑ k∈R,g k := sum_congr rfl fun k hk => other k (ne_of_mem_erase (mem_of_mem_erase hk)) (ne_of_mem_erase hk)
  have hj : j∈(univ.erase i) := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have rest (a : I → ℕ) : ∑ k∈R,a k + a j + a i=∑ k,a k := by
    dsimp only [R];rw [sum_erase_add _ _ hj,sum_erase_add _ _ (mem_univ i)]
  have hf := rest f
  have hg := rest g
  omega

end Green51FoldedBalance

#print axioms Green51FoldedBalance.exchange_quadratic
#print axioms Green51FoldedBalance.sum_swap
