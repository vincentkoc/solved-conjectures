import Erdos722AlignedBlockStep

/-! Construct equally placed disjoint blocks in two prescribed Steiner designs. -/
namespace Erdos722.PrescribedPacking
open Finset Equiv
noncomputable section

def placementCost (t k j : ℕ) := blockFactor t k*(k*j+k*(k*j).choose t)

theorem placementCost_mono (t k : ℕ) : Monotone (placementCost t k) := by
  intro i j le
  dsimp [placementCost]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left k le)
    (Nat.mul_le_mul_left k (Nat.choose_le_choose _ (Nat.mul_le_mul_left k le))))

theorem aligned_induced_matching {v t k : ℕ} {D K : Finset (Finset (Fin v))}
    (design : D.IsBlockDesign t k) (target : K.IsBlockDesign t k)
    (tp : 0<t) (gap : 2*t<k) (large : 4*k≤v) (j : ℕ) (room : placementCost t k j<v) :
    ∃ (U : Finset (Fin v)) (f : Perm (Fin v)), U.card=k*j ∧
      (induced D U).card=j ∧ Set.Pairwise (induced D U : Set (Finset (Fin v))) Disjoint ∧
      ∀ B∈induced D U, B.map f.toEmbedding∈K := by
  classical
  induction j with
  | zero =>
    have emp : induced D ∅=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B hb
      obtain ⟨mem,sub⟩ := mem_filter.mp hb
      have e : B=∅ := Finset.subset_empty.mp sub
      have sz := design.1 B mem
      rw [e,card_empty] at sz
      omega
    exact ⟨∅,1,by simp,by simp [emp],by simp [emp],by simp [emp]⟩
  | succ j ih =>
    have less := (placementCost_mono t k (Nat.le_succ j)).trans_lt room
    obtain ⟨U,f,sz,num,pair,inside⟩ := ih less
    have limit : blockFactor t k*(U.card+k*U.card.choose t)<v := by simpa [sz,placementCost] using less
    obtain ⟨A,a,clear,clean⟩ := clean_block_extension design U tp (by omega) (by omega) large limit
    have room' : blockFactor t k*(U.map f.toEmbedding).card<v := by
      rw [card_map]
      exact (Nat.mul_le_mul_left _ (Nat.le_add_right ..)).trans_lt limit
    obtain ⟨B,b,free⟩ := block_avoiding_points target _ tp (by omega) large room'
    obtain ⟨g,agree,image⟩ := add_image_block f clear free ((design.1 A a).trans (target.1 B b).symm)
    have fresh : A∉induced D U := by
      intro prev
      obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by rw [design.1 A a];omega)
      exact Finset.disjoint_left.mp clear hx ((mem_filter.mp prev).2 hx)
    have add := induced_add a clean
    refine ⟨U∪A,g,?_,?_,?_,?_⟩
    · rw [card_union_of_disjoint clear.symm,sz,design.1 A a,Nat.mul_succ]
    · rw [add,card_insert_of_notMem fresh,num]
    · rw [add]
      exact induced_add_disjoint pair clear
    · intro C mem
      rw [add] at mem
      rcases mem_insert.mp mem with rfl|old
      · rwa [image]
      · have eq : C.map g.toEmbedding=C.map f.toEmbedding := by
          rw [map_eq_image,map_eq_image]
          exact image_congr fun x hx => agree x ((mem_filter.mp old).2 hx)
        exact eq ▸ inside C old

#print axioms placementCost
#print axioms placementCost_mono
#print axioms aligned_induced_matching
end
end Erdos722.PrescribedPacking
