import Green51NestedDeletionSlices

/-! # Counting bad unions when the second sample depends on the first -/

open scoped Pointwise

open Finset
namespace Green51SharpMixedMenus
open scoped Classical
variable {V : Type*} [DecidableEq V]

theorem split_column (F : Finset (Finset V)) (P : Finset V) (D : Finset (Finset V))
    (hit : ∀ B∈F,P⊆B → B\P∈D) :
    (F.filter (P⊆·)).card≤D.card := by
  classical
  apply card_le_card_of_injOn (fun B => B\P)
  · intro B h
    obtain ⟨inF,inc⟩ := mem_filter.mp h
    exact hit B inF inc
  · intro A ha B hb eq
    change A\P=B\P at eq
    have ia := (mem_filter.mp ha).2
    have ib := (mem_filter.mp hb).2
    calc A=(A\P)∪P := (sdiff_union_of_subset ia).symm
         _=(B\P)∪P := by rw [eq]
         _=B := sdiff_union_of_subset ib

theorem split_bound (E : Finset V) {b m : ℕ} (small : m≤b) (F : Finset (Finset V)) (valid : F⊆E.powersetCard b)
    (D : Finset V→Finset (Finset V)) (hit : ∀ P∈E.powersetCard m,∀ B∈F,P⊆B → B\P∈D P)
    {δ : ℝ} (bound : ∀ P∈E.powersetCard m,((D P).card:ℝ)≤δ*(E.card.choose (b-m):ℝ)) :
    (F.card:ℝ)*(b.choose m:ℝ)≤(E.card.choose m:ℝ)*(δ*(E.card.choose (b-m):ℝ)) := by
  classical
  let rel (P B : Finset V) := P⊆B
  have col (B : Finset V) (hb : B∈F) : ((E.powersetCard m).bipartiteBelow rel B).card=b.choose m := by
    obtain ⟨inc,sz⟩ := mem_powersetCard.mp (valid hb)
    have eq : (E.powersetCard m).bipartiteBelow rel B=B.powersetCard m := by
      ext P
      simp only [mem_bipartiteBelow,mem_powersetCard,rel]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans inc,h.2⟩,h.1⟩⟩
    rw [eq,card_powersetCard,sz]
  have row (P : Finset V) (hp : P∈E.powersetCard m) :
      ((F.bipartiteAbove rel P).card:ℝ)≤δ*(E.card.choose (b-m):ℝ) := by
    have cnt := split_column F P (D P) (hit P hp)
    exact (show ((F.bipartiteAbove rel P).card:ℝ)≤(D P).card by exact_mod_cast cnt).trans (bound P hp)
  have eq := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=E.powersetCard m) (t:=F) rel
  rw [sum_congr rfl col,sum_const,smul_eq_mul] at eq
  calc (F.card:ℝ)*(b.choose m:ℝ) = ∑ P∈E.powersetCard m,((F.bipartiteAbove rel P).card:ℝ) := by exact_mod_cast eq.symm
       _ ≤ ∑ _P∈E.powersetCard m,δ*(E.card.choose (b-m):ℝ) := sum_le_sum row
       _ = _ := by simp

end Green51SharpMixedMenus

#print axioms Green51SharpMixedMenus.split_column
#print axioms Green51SharpMixedMenus.split_bound
