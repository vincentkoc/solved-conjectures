import Erdos722AlignedInducedMatching

/-! Enlarge a prescribed point labelling by disjoint matched blocks, keeping its old point values. -/
namespace Erdos722.CriticalPrescriptions
open Finset Equiv PrescribedPacking
noncomputable section

def matchedInside {v : ℕ} (D K : Finset (Finset (Fin v))) (U : Finset (Fin v)) (f : Perm (Fin v)) :=
  (induced D U).filter fun C => C.map f.toEmbedding ∈ K

theorem seeded_placement {v t k : ℕ} {D K : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t k) (e : K.IsBlockDesign t k) (tp : 0 < t) (gap : 2*t ≤ k+1)
    (fit : 4*k ≤ v) (U : Finset (Fin v)) (f : Perm (Fin v)) (j : ℕ)
    (room : let m := U.card+k*j; blockFactor t k*(m+k*m.choose t) < v) :
    ∃ (V : Finset (Fin v)) (g : Perm (Fin v)), U ⊆ V ∧ (∀ x ∈ U, g x = f x) ∧
      V.card = U.card+k*j ∧ matchedInside D K U f ⊆ matchedInside D K V g ∧
      (matchedInside D K V g).card = (matchedInside D K U f).card+j ∧
      Set.Pairwise (↑(matchedInside D K V g \ matchedInside D K U f) : Set (Finset (Fin v))) Disjoint ∧
      ∀ B ∈ matchedInside D K V g \ matchedInside D K U f, Disjoint B U := by
  classical
  induction j with
  | zero => exact ⟨U,f,Subset.rfl,fun _ _ => rfl,by simp,Subset.rfl,by simp,by simp,by simp⟩
  | succ j ih =>
    let m := U.card+k*j
    have step : m ≤ U.card+k*(j+1) := Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.le_succ j)) _
    have smaller : blockFactor t k*(m+k*m.choose t) < v :=
      (Nat.mul_le_mul_left _ (Nat.add_le_add step (Nat.mul_le_mul_left k (Nat.choose_le_choose t step)))).trans_lt room
    obtain ⟨V,g,UV,agree,sz,sub,cnt,pair,free⟩ := ih smaller
    have cost : blockFactor t k*(V.card+k*V.card.choose t) < v := sz ▸ smaller
    obtain ⟨A,am,apart,clean⟩ := clean_block_extension d V tp gap (by omega) fit cost
    have cost' : blockFactor t k*(V.map g.toEmbedding).card < v := by
      rw [card_map]; exact (Nat.mul_le_mul_left _ (Nat.le_add_right ..)).trans_lt cost
    obtain ⟨B,bm,dis⟩ := block_avoiding_points e _ tp (by omega) fit cost'
    obtain ⟨h,same,img⟩ := add_image_block g apart dis ((d.1 A am).trans (e.1 B bm).symm)
    have keep (C : Finset (Fin v)) (inside : C ⊆ V) : C.map h.toEmbedding = C.map g.toEmbedding := by
      rw [map_eq_image,map_eq_image]; exact image_congr fun x hx => same x (inside hx)
    have fresh : A ∉ matchedInside D K V g := by
      intro old
      have inside := (mem_filter.mp (mem_filter.mp old).1).2
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by rw [d.1 A am]; omega)
      exact disjoint_left.mp apart hx (inside hx)
    have next : matchedInside D K (V∪A) h = insert A (matchedInside D K V g) := by
      ext C
      simp only [matchedInside,mem_filter,induced_add am clean,mem_insert]
      constructor
      · rintro ⟨rfl|old,hit⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨old,(keep C (mem_filter.mp old).2) ▸ hit⟩
      · rintro (rfl|⟨old,hit⟩)
        · exact ⟨Or.inl rfl,img ▸ bm⟩
        · exact ⟨Or.inr old,by rwa [keep C (mem_filter.mp old).2]⟩
    have oldA : A ∉ matchedInside D K U f := fun bad => fresh (sub bad)
    have diff : matchedInside D K (V∪A) h \ matchedInside D K U f =
        insert A (matchedInside D K V g \ matchedInside D K U f) := by
      rw [next,insert_sdiff_of_notMem _ oldA]
    have induct (C) (old : C ∈ matchedInside D K V g \ matchedInside D K U f) : C ⊆ V :=
      (mem_filter.mp (mem_filter.mp (mem_sdiff.mp old).1).1).2
    refine ⟨V∪A,h,UV.trans subset_union_left,fun x hx => (same x (UV hx)).trans (agree x hx),?_,?_,?_,?_,?_⟩
    · rw [card_union_of_disjoint apart.symm,sz,d.1 A am,Nat.mul_succ];omega
    · rw [next]; exact sub.trans (subset_insert ..)
    · rw [next,card_insert_of_notMem fresh,cnt]; omega
    · rw [diff]
      intro C hC B hB ne
      rcases mem_insert.mp hC with rfl|c <;> rcases mem_insert.mp hB with rfl|b
      · exact (ne rfl).elim
      · exact apart.mono_right (induct _ b)
      · exact (apart.mono_right (induct _ c)).symm
      · exact pair c b ne
    · rw [diff]
      intro C hC
      rcases mem_insert.mp hC with rfl|old
      · exact apart.mono_right UV
      · exact free C old

#print axioms matchedInside
#print axioms seeded_placement
end
end Erdos722.CriticalPrescriptions
