import Green51HyperplaneSlabs
import Green51MissingDirectionMoments

/-! # Nonsumsets containing the coordinate hyperplane -/

open scoped Pointwise

namespace Green51HyperplaneRoots
open Finset Green51FibreGraphs Green51EventCounts Green51DirectionCounts
open scoped Pointwise Classical
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]

noncomputable def badPatterns (G : Type*) [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G] :
    Finset (Finset G) := univ.filter fun B => ¬ ∃ A, A+A = slab univ B

noncomputable def fixedFamily (G : Type*) [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G] :=
  (badPatterns G).image (slab univ)

theorem bad_families (S : Finset (ZMod 2 × G)) :
    S ∈ fixedFamily G ↔ (∀ v, (0,v) ∈ S) ∧ ¬∃ A, A+A = S := by
  constructor
  · intro h
    obtain ⟨B, hb, rfl⟩ := mem_image.mp h
    exact ⟨fun v => by simp [slab, pack_mem], (mem_filter.mp hb).2⟩
  · rintro ⟨full, noRoot⟩
    have same : slab univ (rows S 1) = S := by
      ext ⟨b,v⟩
      rcases (show ∀ a : ZMod 2, a=0 ∨ a=1 by decide) b with rfl|rfl
      · simp [slab,pack_mem,full]
      · simp [slab,pack_mem,rows]
    refine mem_image.mpr ⟨rows S 1, mem_filter.mpr ⟨mem_univ _, ?_⟩, same⟩
    simpa only [same] using noRoot

theorem pattern_card : (fixedFamily G).card = (badPatterns G).card := by
  apply card_image_of_injective
  intro B D eq
  have h := congrArg (fun A => rows A 1) eq
  simpa [slab_rows] using h

theorem nonsumset_event (large : 1 < Fintype.card G) :
    exceptional (dirs G) univ (fun u (B : Finset G) => u ∉ B+B) = (fixedFamily G).card + 1 := by
  classical
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp large
  let E (u : G) (B : Finset G) := u ∉ B+B
  have member (u : G) (B : Finset G) : u ∈ hits (dirs G) E B ↔ u ∈ dirs G ∧ u ∉ B+B := by
    simp [hits,E]
  have hit (B : Finset G) :
      (hits (dirs G) E B).Nonempty ↔ B = ∅ ∨ ¬∃ A, A+A = slab univ B := by
    constructor
    · rintro ⟨u,hu⟩
      by_cases empty : B=∅
      · exact Or.inl empty
      right
      intro root
      rcases (hyperplane_recognition B).1 root with e|full
      · exact empty e
      · exact ((member u B).1 hu).2 (full.symm ▸ mem_univ u)
    · rintro (rfl|bad)
      · obtain ⟨u,ne⟩ := exists_ne (0 : G)
        exact ⟨u, (member u ∅).2 ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,by simp⟩⟩
      · have positive : B ≠ ∅ := fun eq => bad ((hyperplane_recognition B).2 (Or.inl eq))
        have proper : B+B ≠ univ := fun eq => bad ((hyperplane_recognition B).2 (Or.inr eq))
        obtain ⟨u,hu⟩ : ∃ u, u ∉ B+B := by
          by_contra! all
          exact proper (eq_univ_of_forall all)
        obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr positive
        have zero : (0 : G) ∈ B+B := by simpa only [ZModModule.add_self] using add_mem_add hx hx
        exact ⟨u,(member u B).2 ⟨mem_erase.mpr ⟨fun eq => hu (eq.symm ▸ zero),mem_univ _⟩,hu⟩⟩
  have eventSet : univ.filter (fun B => (hits (dirs G) E B).Nonempty) = insert ∅ (badPatterns G) := by
    ext B
    simp [badPatterns, hit]
  have goodEmpty : (∅ : Finset G) ∉ badPatterns G := by
    simp [badPatterns, hyperplane_recognition]
  rw [pattern_card]
  change (univ.filter fun B => (hits (dirs G) E B).Nonempty).card = _
  rw [eventSet, card_insert_of_notMem goodEmpty]

end Green51HyperplaneRoots

#print axioms Green51HyperplaneRoots.badPatterns
#print axioms Green51HyperplaneRoots.fixedFamily
#print axioms Green51HyperplaneRoots.bad_families
#print axioms Green51HyperplaneRoots.pattern_card
#print axioms Green51HyperplaneRoots.nonsumset_event
