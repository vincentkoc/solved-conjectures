import Green51SizeMenus

/-! # Uniform size counts for sets without a root -/

open scoped Pointwise

namespace Green51ProfileLaws
open Finset Green51DirectionCounts Green51EventCounts Green51MatchingProfiles Green51HyperplaneRoots
open scoped Pointwise Classical
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]

noncomputable def badRows (G : Type*) [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
    (K : Finset ℕ) : Finset (Finset G) := (badPatterns G).filter fun B => B.card∈K

theorem hit_row (large : 1<Fintype.card G) (B : Finset G) :
    (hits (dirs G) miss B).Nonempty ↔ B=∅ ∨ B∈badPatterns G := by
  classical
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp large
  have split (P : G → Finset G → Prop) (u : G) :
      u∈hits (dirs G) P B ↔ u∈dirs G ∧ P u B := by simp [hits]
  have step (u : G) : u∈hits (dirs G) miss B ↔ u≠0 ∧ u∉B+B := by
    rw [split]
    simp [dirs,miss]
  constructor
  · rintro ⟨u,hu⟩
    by_cases e : B=∅
    · exact Or.inl e
    · right
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      intro root
      rcases (hyperplane_recognition B).1 root with h|h
      · exact e h
      · exact ((step _).1 hu).2 (h.symm ▸ mem_univ _)
  · rintro (rfl|bad)
    · obtain ⟨u,hu⟩ := exists_ne (0:G)
      exact ⟨u,(step u).2 ⟨hu,by simp⟩⟩
    · have nr := (mem_filter.mp bad).2
      have proper : B+B≠univ := fun eq => nr ((hyperplane_recognition B).2 (Or.inr eq))
      have pos : B≠∅ := fun eq => nr ((hyperplane_recognition B).2 (Or.inl eq))
      obtain ⟨x,hx⟩ : ∃ x, x∉B+B := by
        by_contra! hall
        exact proper (eq_univ_of_forall hall)
      obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr pos
      have zero : (0:G)∈B+B := by simpa only [ZModModule.add_self] using add_mem_add hz hz
      exact ⟨x,(step x).2 ⟨fun eq => hx (eq.symm ▸ zero),hx⟩⟩

theorem event_row_count (large : 1<Fintype.card G) (K : Finset ℕ) :
    exceptional (dirs G) (menu G K) miss = (badRows G K).card + if 0∈K then 1 else 0 := by
  classical
  let E := (menu G K).filter fun B => (hits (dirs G) miss B).Nonempty
  change E.card=_
  have empty : (∅ : Finset G)∉badPatterns G := by simp [badPatterns,hyperplane_recognition]
  by_cases hK : 0∈K
  · rw [if_pos hK,←card_insert_of_notMem (a:=∅) (s:=badRows G K) (by simp [badRows,empty])]
    congr 1
    ext B
    by_cases e : B=∅ <;> simp [E,menu,badRows,hit_row large,e,hK,and_comm]
  · rw [if_neg hK,add_zero]
    congr 1
    ext B
    by_cases e : B=∅ <;> simp [E,menu,badRows,hit_row large,e,hK,and_comm]

theorem histogram (q : ℕ) (sz : Fintype.card G=8*q) (K : Finset ℕ) :
    (badRows G K).card + (if 0∈K then 1 else 0) ≤ (8*q-1) * weight (4*q) K ∧
      (8*q-1) * weight (4*q) K ≤ (badRows G K).card + (if 0∈K then 1 else 0) +
        (8*q-1).choose 2 * 7^(2*q) := by
  have pos : 0<Fintype.card G := Fintype.card_pos
  have large : 1<Fintype.card G := by omega
  have h := incidence_bounds q sz K
  rw [event_row_count large K] at h
  simpa only [dirs,Finset.card_erase_of_mem (mem_univ (0:G)),card_univ,sz] using h

end Green51ProfileLaws

#print axioms Green51ProfileLaws.badRows
#print axioms Green51ProfileLaws.hit_row
#print axioms Green51ProfileLaws.event_row_count
#print axioms Green51ProfileLaws.histogram
