import Green39CyclicLevelCounts

/-! # Coarea of a sliding cyclic occupancy count -/

open Finset Green39ProgressionErosion Green39CyclicLevelCounts
open scoped Classical

namespace Green39WindowCoarea

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def hit (T : Finset G) (x : G) : ℕ := if x ∈ T then 1 else 0

def window (T : Finset G) (d : G) (N : ℕ) (x : G) : ℕ :=
  ∑ i ∈ range N, hit T (x + i • d)

theorem bound (T : Finset G) (d : G) (N : ℕ) (x : G) : window T d N x ≤ N := by
  calc
    _ ≤ ∑ _i ∈ range N, 1 := sum_le_sum fun i _ => by unfold hit; split <;> decide
    _ = _ := by simp

theorem telescope (T : Finset G) (d : G) (N : ℕ) (x : G) :
    window T d N (x+d) + hit T x = window T d N x + hit T (x + N • d) := by
  let f := fun i : ℕ => hit T (x + i • d)
  have e := (sum_range_succ' f N).symm.trans (sum_range_succ f N)
  simpa [f, window, succ_nsmul, add_comm, add_left_comm, add_assoc] using e

variable [Fintype G]

theorem exact_sum (T : Finset G) (d : G) (N : ℕ) :
    ∑ j ∈ range N, (ends (level (window T d N) j) d).card = (ends T (N • d)).card := by
  rw [coarea _ _ (bound T d N)]
  have diff (x : G) : window T d N x - window T d N (x+d) =
      if x ∈ T ∧ x+N • d ∉ T then 1 else 0 := by
    have eq := telescope T d N x
    by_cases l : x ∈ T <;> by_cases r : x+N • d ∈ T <;> simp [hit,l,r] at eq ⊢ <;> omega
  simp_rw [diff]
  rw [← card_filter]
  congr 1
  ext x
  simp [ends]

#print axioms telescope
#print axioms exact_sum

end Green39WindowCoarea
