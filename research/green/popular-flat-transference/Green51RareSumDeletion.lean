import Green51AffineBlockingSamples
import Green51ShellEditReserve

/-! # Deleting low-multiplicity pairs at a single sample of directions -/

open scoped Pointwise

namespace Green51PopularBlockers

open Finset Module Green50Downsets Green50Sharp Green51PopularLayers
open scoped Classical Pointwise

theorem avoid_directions {n m : ℕ} (A B : Finset (Cube n))
    (rare : ∀ z ∈ B, (representatives A z).card ≤ m) :
    ∃ A' ⊆ A, A.card ≤ A'.card + m*B.card ∧ ∀ z ∈ B, z ∉ A'+A' := by
  let E := B.biUnion (representatives A)
  let A' := A\E
  have count : E.card ≤ m*B.card := by
    calc
      E.card ≤ ∑ z ∈ B, (representatives A z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ B, m := sum_le_sum rare
      _ = _ := by simp [mul_comm]
  refine ⟨A',sdiff_subset,?_,?_⟩
  · have id := card_sdiff_add_card_inter A E
    have le : (A ∩ E).card ≤ E.card := card_le_card inter_subset_right
    change _ ≤ (A\E).card + _
    omega
  · intro z hz hsum
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hsum
    have cancel : x+y+x=y := by ext i; simp [Pi.add_apply,add_right_comm,ZModModule.add_self]
    apply (mem_sdiff.mp hx).2
    apply mem_biUnion.mpr
    exact ⟨x+y,hz,mem_filter.mpr ⟨(mem_sdiff.mp hx).1,by rw [cancel]; exact (mem_sdiff.mp hy).1⟩⟩

theorem delete_sample {n : ℕ} (A : Finset (Cube n)) (b m : ℕ) :
    ∃ A' ⊆ A, A.card ≤ A'.card + m*cost n b ∧
      ∀ S : AffineSubspace (ZMod 2) (Cube n), n ≤ finrank (ZMod 2) S.direction + b →
        (S : Set (Cube n)) ⊆ ↑(A'+A') → (S : Set (Cube n)) ⊆ ↑(frequent A m) := by
  let Z := (frequent A m)ᶜ
  obtain ⟨B,sub,size,detect⟩ := thin b Z
  have rare : ∀ z ∈ B, (representatives A z).card ≤ m := by
    intro z hz
    have no := mem_compl.mp (sub hz)
    simpa [frequent] using no
  obtain ⟨A',small,card,miss⟩ := avoid_directions A B rare
  refine ⟨A',small,card.trans (Nat.add_le_add_left (Nat.mul_le_mul_left m size) _),?_⟩
  intro S rank inside z hz
  by_contra h
  have none := detect S rank (fun x hx sx => miss x hx (inside sx))
  exact none z (mem_compl.mpr h) hz

end Green51PopularBlockers

#print axioms Green51PopularBlockers.avoid_directions
#print axioms Green51PopularBlockers.delete_sample
