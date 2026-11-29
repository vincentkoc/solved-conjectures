import Green51ForbiddenWeightPairs

/-! # Pascal's identity for arbitrary and alternating selections of layers -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset
open scoped Classical BigOperators

def selectionSum (n r : ℕ) (f : ℕ→ℕ) := ∑ i ∈ range r, f i * n.choose i

theorem selection_eq (n r : ℕ) (S : Finset ℕ) :
    selectionSum n r (fun i => if i ∈ S then 1 else 0) = totalWeight (n.choose ·) ((range r).filter (· ∈ S)) := by
  simp [selectionSum,totalWeight,sum_filter,ite_mul]

theorem pascal_sum (n r : ℕ) (f : ℕ→ℕ) :
    selectionSum (n + 1) (r + 1) f = selectionSum n (r + 1) f + selectionSum n r (fun i => f (i + 1)) := by
  induction r with
  | zero => simp [selectionSum]
  | succ r ih =>
    unfold selectionSum at ih ⊢
    rw [sum_range_succ _ (r + 1),sum_range_succ (fun i => f i * n.choose i) (r + 1),
      sum_range_succ (fun i => f (i + 1) * n.choose i) r,Nat.choose_succ_succ]
    rw [Nat.mul_add,ih]
    simp only [Nat.succ_eq_add_one]
    omega

def alternating (s : ℕ) : Finset ℕ := (range s).filter fun i => i % 2 ≠ s % 2

theorem alternating_sum (n s : ℕ) :
    totalWeight ((n + 1).choose ·) (alternating s) = ballSum n s := by
  induction s using Nat.twoStepInduction with
  | zero => simp [alternating,ballSum,totalWeight]
  | one =>
    rw [show alternating 1 = ({0} : Finset ℕ) by decide]
    simp [ballSum,totalWeight]
  | more s ih _ =>
    have eq : alternating (s + 2) = insert (s + 1) (alternating s) := by
      ext i
      simp only [alternating,mem_filter,mem_range,mem_insert]
      omega
    have no : s + 1 ∉ alternating s := by simp [alternating]
    rw [eq]
    simp only [ballSum,totalWeight] at ih ⊢
    rw [sum_insert no,ih,sum_range_succ _ (s + 1),sum_range_succ _ s,Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    omega

theorem pascal_ball (n s : ℕ) : ballSum (n + 1) (s + 1) = ballSum n (s + 1) + ballSum n s := by
  simpa [selectionSum,ballSum,totalWeight] using pascal_sum n s (fun _ => 1)

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.selectionSum
#print axioms Green51SymmetricLayers.selection_eq
#print axioms Green51SymmetricLayers.pascal_sum
#print axioms Green51SymmetricLayers.alternating
#print axioms Green51SymmetricLayers.alternating_sum
#print axioms Green51SymmetricLayers.pascal_ball
