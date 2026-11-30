import Green32ShortRatioCatalogue

/-! # Selecting many directions with uniformly small interval intersections -/

namespace Green32GreedyGapDirections

open Finset Green32ShortRatioCatalogue
open scoped Classical

theorem extract {α : Type*} [DecidableEq α] (I : Finset α) (bad : α → Finset α) (B : ℕ)
    (degree : ∀ i∈I,(bad i).card ≤ B) :
    ∃ J ⊆ I, I.card ≤ J.card*(B+1) ∧
      ∀ i∈J,∀ j∈J,i≠j → j∉bad i ∨ i∉bad j := by
  classical
  induction I using Finset.strongInduction with
  | H I ih =>
    by_cases empty : I=∅
    · subst I; exact ⟨∅,by simp,by simp,by simp⟩
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
    let R := insert i (bad i)
    let K := I \ R
    have sub : K⊆I := sdiff_subset
    have ik : i∉K := by simp [K,R]
    have strict : K⊂I := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => ik (eq ▸ hi)⟩
    obtain ⟨J,sj,sz,ok⟩ := ih K strict (fun j hj => degree j (sub hj))
    have ij : i∉J := fun h => ik (sj h)
    have gone : R.card ≤ B+1 := (card_insert_le _ _).trans (Nat.add_le_add_right (degree i hi) 1)
    refine ⟨insert i J,insert_subset hi (sj.trans sub),?_,?_⟩
    · have count : I.card ≤ K.card+R.card := by
        calc I.card ≤ (K∪R).card := card_le_card (by
               intro x hx; by_cases h : x∈R
               · exact mem_union_right _ h
               · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))
             _ ≤ _ := card_union_le ..
      rw [card_insert_of_notMem ij,Nat.add_mul,Nat.one_mul]
      omega
    · intro x hx y hy ne
      rcases mem_insert.mp hx with rfl|xj
      · rcases mem_insert.mp hy with rfl|yj
        · exact False.elim (ne rfl)
        · exact Or.inl (fun e => (mem_sdiff.mp (sj yj)).2 (mem_insert_of_mem e))
      · rcases mem_insert.mp hy with rfl|yj
        · exact Or.inr (fun e => (mem_sdiff.mp (sj xj)).2 (mem_insert_of_mem e))
        · exact ok x xj y yj ne

variable {p : ℕ} [Fact p.Prime]

noncomputable def bad (D : ℕ) (d : ZMod p) : Finset (ZMod p) :=
  (ratios p D).image (fun r => d*r)

theorem directions (I : Finset (ZMod p)) (D : ℕ) (nz : ∀ d∈I,d≠0) :
    ∃ J ⊆ I, I.card ≤ J.card*((2*D+1)^2+1) ∧ ∀ d∈J,∀ e∈J,d≠e →
      e/d∉ratios p D ∨ d/e∉ratios p D := by
  obtain ⟨J,sub,sz,ok⟩ := extract I (bad D) ((2*D+1)^2) (fun d _ =>
    card_image_le.trans (count p D))
  refine ⟨J,sub,sz,?_⟩
  intro d hd e he ne
  have f {x y : ZMod p} (yx : y≠0) (h : x∉bad D y) : x/y∉ratios p D := by
    intro ys
    exact h (mem_image.mpr ⟨x/y,ys,by field_simp⟩)
  exact (ok d hd e he ne).imp (f (nz d (sub hd))) (f (nz e (sub he)))

end Green32GreedyGapDirections

#print axioms Green32GreedyGapDirections.directions
