import Green91RepeatedEdgeQueries

/-! # Truncating an edge-query decision tree at a pathwise query budget -/

open Finset Green91FairTranscriptBudget Green91AdaptiveQueryCylinder

namespace Green91TruncatedEdgeQueries

variable {E O : Type*} [DecidableEq E]

def visited (A : Finset E) : Tree E O → ℕ
  | .leaf _ => 0
  | .ask e no yes => (if e ∈ A then visited A yes else visited A no)+1

def truncate (fallback : O) : ℕ → Tree E O → Tree E O
  | _, .leaf o => .leaf o
  | 0, .ask _ _ _ => .leaf fallback
  | k+1, .ask e no yes => .ask e (truncate fallback k no) (truncate fallback k yes)

omit [DecidableEq E] in
theorem limited (o : O) (k : ℕ) (T : Tree E O) : depth (truncate o k T) ≤ k := by
  induction k generalizing T with
  | zero => cases T <;> rfl
  | succ k ih =>
    cases T with
    | leaf => exact Nat.zero_le _
    | ask e no yes =>
      exact Nat.add_le_add_right (max_le (ih no) (ih yes)) _

theorem kept (A : Finset E) (o : O) (k : ℕ) (T : Tree E O) (h : List (E × Bool))
    (short : visited A T ≤ k) : (run A (truncate o k T) h).2 = (run A T h).2 := by
  induction k generalizing T h with
  | zero =>
    cases T with
    | leaf => rfl
    | ask e no yes => simp [visited] at short
  | succ k ih =>
    cases T with
    | leaf => rfl
    | ask e no yes =>
      by_cases he : e ∈ A
      · simp only [truncate,run,if_pos he]
        exact ih _ _ (by simpa only [visited,if_pos he,Nat.add_le_add_iff_right] using short)
      · simp only [truncate,run,if_neg he]
        exact ih _ _ (by simpa only [visited,if_neg he,Nat.add_le_add_iff_right] using short)

#print axioms kept
end Green91TruncatedEdgeQueries
