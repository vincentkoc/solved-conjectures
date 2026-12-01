import WeighingThreePatch
import WeighingThreeTile
import WeighingThreeEditCount

/-! Editing a ternary matrix of order divisible by four to an original weight-three weighing matrix. -/

set_option pp.fullNames true

namespace WeighingMatrix.ThreeStability

open Finset Matrix

variable {n : ℕ} {W : Square n}

theorem repair_original (ht : Ternary W) (hn : 4∣n) :
    ∃ V : Square n, IsWeighingMatrix 3 V ∧
      (∀ i∈rowCover W,∀ j,V i j=W i j) ∧
      (∀ j∈colCover W,∀ i,V i j=W i j) ∧ (editCount W V:ℤ)≤103*energy W := by
  classical
  obtain ⟨l,hl⟩ := hn
  let k := l-(blocks W).card
  have hrow := rows_packed W ht
  have hcol := cols_packed W ht
  have hle := card_le_univ (rowCover W)
  rw [Fintype.card_fin,hrow] at hle
  have hR : ((rowCover W)ᶜ).card=4*k := by rw [card_compl,Fintype.card_fin,hrow]; dsimp [k]; omega
  have hC : ((colCover W)ᶜ).card=4*k := by rw [card_compl,Fintype.card_fin,hcol]; dsimp [k]; omega
  obtain ⟨F,hf,hd⟩ := tile_filling (α:=RowsLeft W) (β:=ColsLeft W) (by simpa using hR) (by simpa using hC)
  let V := patch W F
  have hv : IsWeighingMatrix 3 V := patch_original W ht hf hd
  have hk (i) (hi : i∈rowCover W) (j) : V i j=W i j := patch_keeps W F hi j
  refine ⟨V,hv,hk,?_,?_⟩
  · intro j hj i
    by_cases hi : i∈rowCover W
    · exact hk i hi j
    · have hz : W i j=0 := by
        by_contra h
        exact hi (col_covered W hj (row_col.mpr (mem_support.mpr h)))
      simp [V,patch,hi,hj,hz]
  · have he := distance_on_remainder ht hv hk
    have hleft : (((rowCover W)ᶜ).card:ℤ)=(n:ℤ)-4*((blocks W).card:ℤ) := by
      rw [card_compl,Fintype.card_fin,hrow,Nat.cast_sub hle]
      push_cast
      rfl
    rw [hleft] at he
    linarith [remainder_bound W ht]

#print axioms WeighingMatrix.ThreeStability.repair_original

end WeighingMatrix.ThreeStability
