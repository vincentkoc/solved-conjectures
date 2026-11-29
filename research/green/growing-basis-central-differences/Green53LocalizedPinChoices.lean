import Green53LocalizedShiftLayout

/-! # Choosing one coordinate bin per row for both points of every prescribed difference -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53GrowingShiftPairs
open scoped Classical

def shift_extras {K n : ℕ} (b : Fin K → Frame n) (y : Cube n) : Option (Fin K) → Finset (Fin n)
  | none => ∅
  | some i => mixed_first (b i y)

theorem localized_pins {K n M r u : ℕ} [NeZero M] (b : Fin K → Frame n) (y : Cube n)
    (enough : M*r≤u) (clean : b∉collision_frames K (near_words n u)) :
    ∃ (o : Option (Fin K)) (f : Fin K → Fin M) (E : Finset (Fin n)) (p : Fin K → Finset (Fin n)),
      E.card≤u ∧ labelled_sites p ⊆ layout_core o f E ∧ ∀ i,
        (some i=o → p i=paired_pins (b i y)) ∧
        (some i≠o → p i⊆zeros (b i y) ∧ (p i).card=r) := by
  classical
  obtain ⟨o,normal,near⟩ := choose_row b y clean
  let E := shift_extras b y o
  have size : E.card≤u := by
    cases o with
    | none => simp [E,shift_extras]
    | some i => exact card_image_le.trans ((mixed_count (b i y)).trans (near i rfl).le)
  have choose_at (i : Fin K) : ∃ (v : Fin M) (P : Finset (Fin n)),
      (some i=o → P=paired_pins (b i y)) ∧
      (some i≠o → P⊆zeros (b i y) ∧ P⊆shift_bin n v ∧ P.card=r) := by
    by_cases e : some i=o
    · exact ⟨0,_,fun _ => rfl,fun ne => (ne e).elim⟩
    · obtain ⟨v,P,z,bin,sz⟩ := pin_bin (b i y) (enough.trans (normal i e))
      exact ⟨v,P,fun eq => (e eq).elim,fun _ => ⟨z,bin,sz⟩⟩
  choose f p hp using choose_at
  refine ⟨o,f,E,p,size,?_,fun i => ⟨(hp i).1,fun ne => ⟨((hp i).2 ne).1,((hp i).2 ne).2.2⟩⟩⟩
  rintro ⟨i,j⟩ hj
  have pin := (mem_labelled_sites p i j).mp hj
  by_cases he : some i=o
  · apply in_special_core o f E he
    rw [(hp i).1 he] at pin
    simpa only [E,←he,shift_extras,paired_pins] using pin
  · exact in_ordinary_core o f E (((hp i).2 he).2.1 pin)

end Green53GrowingShiftPairs

#print axioms Green53GrowingShiftPairs.shift_extras
#print axioms Green53GrowingShiftPairs.localized_pins
