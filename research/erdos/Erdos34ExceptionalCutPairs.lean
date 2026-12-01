import Erdos34PermutationPrefixSums

/-! Each exceptional cut is incident with at most n nonempty intervals. -/

open Finset Erdos34PermutationPrefixSums

namespace Erdos34ExceptionalCutPairs

def incident {n : ℕ} (f : Fin (n+1) → ℤ) (c : Fin (n+1)) : Finset ℤ :=
  ((univ : Finset (Fin (n+1))).erase c).image (fun j => f (max c j)-f (min c j))

theorem card_incident {n : ℕ} (f : Fin (n+1) → ℤ) (c : Fin (n+1)) :
    (incident f c).card ≤ n := by
  calc
    _ ≤ ((univ : Finset (Fin (n+1))).erase c).card := card_image_le
    _ = n := by simp

theorem left_incident {n : ℕ} (f : Fin (n+1) → ℤ) {i j : Fin (n+1)} (h : i<j) :
    f j-f i∈incident f i := by
  apply mem_image.mpr
  exact ⟨j,mem_erase.mpr ⟨h.ne',mem_univ _⟩,by rw [max_eq_right h.le,min_eq_left h.le]⟩

theorem right_incident {n : ℕ} (f : Fin (n+1) → ℤ) {i j : Fin (n+1)} (h : i<j) :
    f j-f i∈incident f j := by
  apply mem_image.mpr
  exact ⟨i,mem_erase.mpr ⟨h.ne,mem_univ _⟩,by rw [max_eq_left h.le,min_eq_right h.le]⟩

def losses {n : ℕ} (f : Fin (n+1) → ℤ) (bad : Finset (Fin (n+1))) : Finset ℤ :=
  bad.biUnion (incident f)

theorem card_losses {n : ℕ} (f : Fin (n+1) → ℤ) (bad : Finset (Fin (n+1))) :
    (losses f bad).card ≤ bad.card*n := by
  calc
    _ ≤ ∑ i∈bad,(incident f i).card := card_biUnion_le
    _ ≤ ∑ _i∈bad,n := sum_le_sum (fun i _ => card_incident f i)
    _ = _ := by simp

end Erdos34ExceptionalCutPairs
