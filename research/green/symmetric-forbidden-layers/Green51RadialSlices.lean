import Green51EvenLayerExtremizers
import Green51PascalLayerSums

/-! # Slicing a radial family into two smaller cubes -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset
open scoped Classical BigOperators

def slice (n b : ℕ) (S : Finset ℕ) := (range (n + 1)).filter (fun i => i + b ∈ S)

theorem slice_mass (n : ℕ) {S : Finset ℕ} (inside : S ⊆ range (n + 2)) :
    totalWeight ((n + 1).choose ·) S = totalWeight (n.choose ·) (slice n 0 S) + totalWeight (n.choose ·) (slice n 1 S) := by
  let f := fun i : ℕ => if i ∈ S then 1 else 0
  have eq : (range (n + 2)).filter (· ∈ S) = S := by ext i; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => inside h)
  have x := pascal_sum n (n + 1) f
  have a : selectionSum n (n + 2) f = selectionSum n (n + 1) f := by
    unfold selectionSum
    rw [sum_range_succ,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp
  rw [a] at x
  have s0 : ((range (n + 1)).filter (· ∈ S)) = slice n 0 S := by simp [slice]
  have s1 : selectionSum n (n + 1) (fun i => f (i + 1)) = totalWeight (n.choose ·) (slice n 1 S) := by
    simp [selectionSum,totalWeight,slice,f,sum_filter,ite_mul]
  simpa only [f,selection_eq,eq,s0] using x.trans (congrArg (selectionSum n (n + 1) f + ·) s1)

theorem slice_safe {n d b : ℕ} (bit : b ≤ 1) {S : Finset ℕ} (avoid : Avoids (n + 1) d S) :
    Avoids n d (slice n b S) := by
  intro i hi j hj poss
  obtain ⟨a,c,u,x,y,z,room⟩ := poss
  exact avoid (i + b) (mem_filter.mp hi).2 (j + b) (mem_filter.mp hj).2
    ⟨a,c,u + b,by omega,by omega,z,by omega⟩

theorem parity_slices {m s : ℕ} (sm : s ≤ m) {S : Finset ℕ} (inside : S ⊆ range (2 * m + 2))
    (avoid : Avoids (2 * m + 1) (2 * s) S) :
    totalWeight ((2 * m + 1).choose ·) S ≤ 2 * (ballSum (2 * m) s + ballSum (2 * m) (min s (2 * m + 1 - 3 * s))) := by
  rw [slice_mass (2 * m) inside]
  have a := even_bound sm (filter_subset ..) (slice_safe (by decide : 0 ≤ 1) avoid)
  have b := even_bound sm (filter_subset ..) (slice_safe (by decide : 1 ≤ 1) avoid)
  exact (Nat.add_le_add a b).trans_eq (two_mul _).symm

theorem outside_bound {n s : ℕ} {S : Finset ℕ} (inside : S ⊆ range (n + 1)) (fit : 2 * s ≤ n)
    (avoid : Avoids n (2 * s) S) : totalWeight (n.choose ·) S ≤ 2 * ballSum n s := by
  rw [weight_parts inside fit avoid]
  have le (A : Finset ℕ) (sub : A ⊆ range s) : totalWeight (n.choose ·) A ≤ ballSum n s :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have a := le (lowTail s S) (filter_subset ..)
  have b := le (highTail n s S) (filter_subset ..)
  omega

theorem odd_bound {m s : ℕ} {S : Finset ℕ} (sm : s ≤ m) (inside : S ⊆ range (2 * m + 2))
    (avoid : Avoids (2 * m + 1) (2 * s) S) :
    totalWeight ((2 * m + 1).choose ·) S ≤ 2 * (ballSum (2 * m) s + ballSum (2 * m) (min (s - 1) (2 * m + 1 - 3 * s))) := by
  by_cases cut : 2 * m + 1 - 3 * s ≤ s - 1
  · simpa only [min_eq_right cut,min_eq_right (show 2 * m + 1 - 3 * s ≤ s by omega)] using
      parity_slices sm inside avoid
  · obtain _|s := s
    · have b := outside_bound inside (by omega : 2 * 0 ≤ 2 * m + 1) avoid
      simpa [ballSum,totalWeight] using b
    · have b := outside_bound inside (by omega : 2 * (s + 1) ≤ 2 * m + 1) avoid
      simpa only [pascal_ball,Nat.add_sub_cancel,min_eq_left (show s ≤ 2 * m + 1 - 3 * (s + 1) by omega)] using b

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.slice
#print axioms Green51SymmetricLayers.slice_mass
#print axioms Green51SymmetricLayers.slice_safe
#print axioms Green51SymmetricLayers.parity_slices
#print axioms Green51SymmetricLayers.outside_bound
#print axioms Green51SymmetricLayers.odd_bound
