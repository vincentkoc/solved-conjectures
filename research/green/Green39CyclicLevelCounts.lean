import Green39ProgressionErosion

/-! # Levels of an integer-valued function on a finite group -/

open Finset Green39ProgressionErosion
open scoped Classical

namespace Green39CyclicLevelCounts

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def level (f : G → ℕ) (j : ℕ) : Finset G := univ.filter fun x => j < f x

private theorem levels_between {a b N : ℕ} (ha : a ≤ N) :
    (∑ j ∈ range N, if j < a ∧ b ≤ j then 1 else 0) = a-b := by
  rw [← card_filter]
  have eq : (range N).filter (fun j => j < a ∧ b ≤ j) = Ico b a := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [eq, Nat.card_Ico]

theorem coarea (f : G → ℕ) (d : G) {N : ℕ} (hf : ∀ x, f x ≤ N) :
    ∑ j ∈ range N, (ends (level f j) d).card = ∑ x, (f x - f (x+d)) := by
  have count (j : ℕ) : (ends (level f j) d).card =
      ∑ x, if j < f x ∧ f (x+d) ≤ j then 1 else 0 := by
    have eq : ends (level f j) d = univ.filter (fun x => j < f x ∧ f (x+d) ≤ j) := by
      ext x
      simp [ends, level]
    rw [eq, card_filter]
  simp_rw [count]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => levels_between (hf x)

#print axioms coarea

end Green39CyclicLevelCounts
