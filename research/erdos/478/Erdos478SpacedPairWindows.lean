import Erdos478DeficitAfterWindowErasures

/-! Factorial collisions whose intervals are separated by more than the deletion diameter. -/
namespace Erdos478.RobustHalves
open Finset

theorem spaced_pair_erasure {V : Type*} [DecidableEq V] (J : Finset ℕ)
    (E : Finset (ℕ × ℕ)) (H : ℕ) (f : ℕ → V) (W : Finset (Finset ℕ))
    (ends : ∀ e ∈ E, e.1 ∈ J ∧ e.1 + e.2 ∈ J)
    (pos : ∀ e ∈ E, 0 < e.2)
    (sep : ∀ e ∈ E, ∀ d ∈ E, e ≠ d → e.1 ≤ d.1 → e.1 + e.2 + H < d.1)
    (values : ∀ e ∈ E, f e.1 = f (e.1 + e.2))
    (width : ∀ w ∈ W, ∀ x ∈ w, ∀ y ∈ w, x ≤ y + H) :
    let S := J \ W.biUnion id
    (S.image f).card + E.card ≤ S.card + W.card := by
  apply erased_pairs_bound J E Prod.fst (fun e => e.1 + e.2) f W
    (fun e he => (ends e he).2) (fun e he => (ends e he).1)
  · intro e he d hd eq
    by_contra ne
    rcases le_total e.1 d.1 with le|le
    · have := sep e he d hd ne le
      dsimp at eq
      omega
    · have := sep d hd e he (Ne.symm ne) le
      dsimp at eq
      omega
  · intro e he d hd eq
    have := pos e he
    by_cases same : e = d
    · subst d
      omega
    rcases le_total e.1 d.1 with le|le
    · have := sep e he d hd same le
      omega
    · have := sep d hd e he (Ne.symm same) le
      omega
  · exact values
  · intro w hw
    apply card_le_one.mpr
    have directed (e d : ℕ × ℕ) (he : e ∈ E) (hd : d ∈ E) (le : e.1 ≤ d.1)
        (a : e.1 ∈ w ∨ e.1 + e.2 ∈ w) (b : d.1 ∈ w ∨ d.1 + d.2 ∈ w) : e = d := by
      by_contra ne
      have far := sep e he d hd ne le
      rcases a with a|a <;> rcases b with b|b <;> have := width w hw _ b _ a <;> omega
    intro e he d hd
    obtain ⟨me,hit⟩ := mem_filter.mp he
    obtain ⟨md,hit'⟩ := mem_filter.mp hd
    rcases le_total e.1 d.1 with le|le
    · exact directed e d me md le hit hit'
    · exact (directed d e md me le hit' hit).symm

#print axioms spaced_pair_erasure
end Erdos478.RobustHalves
