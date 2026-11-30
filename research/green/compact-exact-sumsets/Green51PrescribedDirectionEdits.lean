import Green51CompactCubeWitnesses

/-! # Editing independent roots to realize a sparse complement -/

open scoped Pointwise

open Finset Green33BinaryDirections
open scoped Classical Pointwise

namespace Green51ExactMasks

theorem edit_with_certificate {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (two : ∀ v : V,v+v=0) (D A W : Finset V) (safe : Disjoint (A+A) D) (cert : W+W = Dᶜ) :
    ∃ C : Finset V,C+C = Dᶜ ∧ (A \ C).card ≤ D.card * W.card ∧ (C \ A).card ≤ W.card := by
  let B := A \ (D+W)
  let C := B ∪ W
  have plus : W ⊆ C := subset_union_right
  have cross {a w : V} (ha : a ∈ B) (hw : w ∈ W) : a+w ∉ D := by
    intro h
    have bad := add_mem_add h hw
    rw [add_assoc,two,add_zero] at bad
    exact (mem_sdiff.mp ha).2 bad
  refine ⟨C,?_,?_,?_⟩
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
      apply mem_compl.mpr
      rcases mem_union.mp ha with aB | aW <;> rcases mem_union.mp hb with bB | bW
      · exact disjoint_left.mp safe (add_mem_add (mem_sdiff.mp aB).1 (mem_sdiff.mp bB).1)
      · exact cross aB bW
      · simpa only [add_comm b a] using cross bB aW
      · exact mem_compl.mp (cert ▸ add_mem_add aW bW)
    · rw [←cert]
      exact add_subset_add plus plus
  · have kept : A \ C ⊆ D+W := by
      intro a ha
      by_contra h
      exact (mem_sdiff.mp ha).2 (mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,h⟩))
    exact (card_le_card kept).trans Finset.card_add_le
  · apply card_le_card
    intro w hw
    rcases mem_union.mp (mem_sdiff.mp hw).1 with h | h
    · exact False.elim ((mem_sdiff.mp hw).2 (mem_sdiff.mp h).1)
    · exact h

theorem edit_root (n : ℕ) (D A : Finset (Cube n)) (zero : 0 ∉ D)
    (safe : Disjoint (A+A) D) (space : 1600*D.card + 4 ≤ 2^((n+1)/2))
    (budget : D.card^2 ≤ 2^((n+1)/2)) :
    ∃ C : Finset (Cube n), C+C = Dᶜ ∧
      (A \ C).card + (C \ A).card ≤ (D.card+1)*(3*2^((n+1)/2) + 384*D.card^2) := by
  obtain ⟨W,cert,cost⟩ := cube_witness n D zero space budget
  obtain ⟨C,eq,del,ins⟩ := edit_with_certificate cube_two D A W safe cert
  refine ⟨C,eq,?_⟩
  calc _ ≤ D.card*W.card+W.card := Nat.add_le_add del ins
       _ = (D.card+1)*W.card := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ cost

theorem compact_order {n : ℕ} (large : 44 ≤ n) (D : Finset (Cube n)) (zero : 0 ∉ D)
    (sparse : D.card^2 ≤ 2^((n+1)/2)) :
    ∃ W : Finset (Cube n),W+W = Dᶜ ∧ W.card ≤ 387*2^((n+1)/2) ∧
      2^n - D.card ≤ W.card^2 := by
  have q : 4194304 ≤ 2^((n+1)/2) :=
    calc 4194304 = 2^22 := by decide
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have cap : 1600*D.card+4 ≤ 2^((n+1)/2) := by
    by_cases small : D.card ≤ 1601
    · omega
    · have mul := Nat.mul_le_mul_right D.card (show 1602 ≤ D.card by omega)
      rw [pow_two] at sparse
      omega
  obtain ⟨W,eq,sz⟩ := cube_witness n D zero cap sparse
  refine ⟨W,eq,by omega,?_⟩
  have count : (W+W).card ≤ W.card*W.card := Finset.card_add_le
  rwa [eq,card_compl,cube_card,←pow_two] at count

end Green51ExactMasks

#print axioms Green51ExactMasks.edit_with_certificate
#print axioms Green51ExactMasks.edit_root
#print axioms Green51ExactMasks.compact_order
