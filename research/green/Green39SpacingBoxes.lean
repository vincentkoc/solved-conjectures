import Mathlib.Data.Real.Basic
import Green39SpacingLowerBounds
import Green39HoleGapMarginal

/-! # Counting simultaneous lower bounds on any embedded list of gap coordinates -/

open Finset Green39HoleGapMarginal
open scoped Classical

namespace Green39SpacingBoxes

variable {α ι : Type*} [Fintype α] [DecidableEq ι]

noncomputable def request (e : α ↪ ι) (v : α → ℕ) : ι →₀ ℕ :=
  ∑ a, Finsupp.single (e a) (v a)

theorem value (e : α ↪ ι) (v : α → ℕ) (a : α) : request e v (e a) = v a := by
  classical
  simp [request, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem total [Fintype ι] (e : α ↪ ι) (v : α → ℕ) : ∑ i, request e v i = ∑ a, v a := by
  classical
  simp only [request, Finsupp.finsetSum_apply]
  rw [sum_comm]
  simp [Finsupp.single_apply]

theorem satisfied (e : α ↪ ι) (v : α → ℕ) (f : ι →₀ ℕ) :
    request e v ≤ f ↔ ∀ a, v a ≤ f (e a) := by
  constructor
  · exact fun h a => value e v a ▸ h (e a)
  · intro h i
    by_cases hit : ∃ a, e a=i
    · obtain ⟨a,rfl⟩ := hit
      rw [value]
      exact h a
    · push Not at hit
      simp [request, Finsupp.finsetSum_apply, hit]

theorem count [Fintype ι] (e : α ↪ ι) (v : α → ℕ) (n : ℕ) (room : (∑ a, v a) ≤ n) :
    (((univ : Finset ι).finsuppAntidiag n).filter (fun f => ∀ a, v a ≤ f (e a))).card =
      tail (Fintype.card ι) n (∑ a, v a) := by
  have h := Green39SpacingLowerBounds.count (request e v) (n-∑ a, v a)
  simpa only [total, Nat.sub_add_cancel room, satisfied, tail] using h

theorem tail_ratio {k n v : ℕ} (kp : 0 < k) (room : v ≤ n) :
    (tail k n v : ℝ)/(tail k n 0 : ℝ) =
      ((k+n-1-v).choose (k-1):ℝ)/((k+n-1).choose (k-1):ℝ) := by
  have top (s : ℕ) : (k+s-1).choose s=(k+s-1).choose (k-1) := by
    rw [← Nat.choose_symm (show s ≤ k+s-1 by omega)]
    congr 1
    omega
  simp only [tail, Nat.sub_zero]
  rw [top (n-v), top n, show k+(n-v)-1=k+n-1-v by omega]

#print axioms value
#print axioms total
#print axioms satisfied
#print axioms count
#print axioms tail_ratio

end Green39SpacingBoxes
