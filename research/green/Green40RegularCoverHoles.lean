import Mathlib

/-! # The exact mean number of holes after a fixed budget of centres

The incidence graph may have different finite types for points and centres.
This fixed-budget count supplies the partial cover in the covering-code
recursion of Krivelevich, Sudakov and Vu, as specialized by Shapiro.
-/

open Finset
open scoped Classical

namespace Green40RegularCoverHoles

variable {P C : Type*} [Fintype P] [Fintype C]

/-- Points having no incident centre in the selected set. -/
noncomputable def missed (covers : P → Finset C) (T : Finset C) : Finset P :=
  univ.filter fun x => Disjoint T (covers x)

omit [Fintype C] in
@[simp] theorem mem_missed {covers : P → Finset C} {T : Finset C} {x : P} :
    x ∈ missed covers T ↔ Disjoint T (covers x) := by simp [missed]

/-- Points missed by every entry of a tuple of centres, including repeated entries. -/
noncomputable def holes (covers : P → Finset C) {k : ℕ} (t : Fin k → C) : Finset P :=
  univ.filter fun x => ∀ i, t i ∉ covers x

theorem sum_holes (covers : P → Finset C) {d : ℕ} (deg : ∀ x, (covers x).card = d)
    (k : ℕ) :
    ∑ t : Fin k → C, (holes covers t).card =
      Fintype.card P * (Fintype.card C - d)^k := by
  classical
  simp only [holes, Finset.card_filter]
  rw [Finset.sum_comm]
  have point (x : P) :
      (∑ t : Fin k → C, if ∀ i, t i ∉ covers x then 1 else 0) =
        (Fintype.card C - d)^k := by
    rw [← Finset.card_filter]
    have eqn : (univ.filter fun t : Fin k → C => ∀ i, t i ∉ covers x) =
        Fintype.piFinset (fun _ : Fin k => (covers x)ᶜ) := by
      ext t
      simp
    rw [eqn, Fintype.card_piFinset_const, Finset.card_compl, deg]
  simp [point]

theorem exists_partial_cover [Nonempty C] (covers : P → Finset C) {d : ℕ}
    (deg : ∀ x, (covers x).card = d) (k : ℕ) :
    ∃ T : Finset C, T.card ≤ k ∧
      (missed covers T).card * (Fintype.card C)^k ≤
        Fintype.card P * (Fintype.card C - d)^k := by
  classical
  obtain ⟨t, ht⟩ := Finite.exists_min (fun t : Fin k → C => (holes covers t).card)
  refine ⟨univ.image t, by simpa using (card_image_le (s := (univ : Finset (Fin k))) (f := t)), ?_⟩
  have same : missed covers (univ.image t) = holes covers t := by
    ext x
    simp [missed, holes, Finset.disjoint_left]
  rw [same, ← sum_holes covers deg k]
  calc
    _ = ∑ _ : Fin k → C, (holes covers t).card := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum fun i _ => ht i

#print axioms sum_holes
#print axioms exists_partial_cover

end Green40RegularCoverHoles
