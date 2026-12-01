import WeighingThreeBlockPartition
import WeighingThreeStabilityBound

/-! Simultaneous disjoint row and column packing with a common bound on the remainder. -/

set_option pp.fullNames true

namespace WeighingMatrix.ThreeStability

open Finset

variable {n : ℕ} (W : Square n)

noncomputable def blocks : Finset (Finset (Fin n) × Finset (Fin n)) := by
  classical exact univ.filter fun p => IsolatedBlock W p.1 p.2

theorem mem_blocks {p : Finset (Fin n) × Finset (Fin n)} :
    p∈blocks W ↔ IsolatedBlock W p.1 p.2 := by classical simp [blocks]

noncomputable def rowCover := (blocks W).biUnion Prod.fst

noncomputable def colCover := (blocks W).biUnion Prod.snd

theorem row_disjoint (ht : Ternary W) : (↑(blocks W) : Set (Finset (Fin n) × Finset (Fin n))).PairwiseDisjoint Prod.fst := by
  intro p hp q hq hpq
  apply disjoint_left.mpr
  intro r hr hr'
  have he := block_eq_of_row ht ((mem_blocks W).mp hp) ((mem_blocks W).mp hq) hr hr'
  exact hpq (Prod.ext he.1 he.2)

theorem col_disjoint (ht : Ternary W) : (↑(blocks W) : Set (Finset (Fin n) × Finset (Fin n))).PairwiseDisjoint Prod.snd := by
  intro p hp q hq hpq
  apply disjoint_left.mpr
  intro c hc hc'
  have he := block_eq_of_col ht ((mem_blocks W).mp hp) ((mem_blocks W).mp hq) hc hc'
  exact hpq (Prod.ext he.1 he.2)

theorem rows_packed (ht : Ternary W) : (rowCover W).card=4*(blocks W).card := by
  unfold rowCover
  rw [card_biUnion (row_disjoint W ht)]
  rw [sum_congr rfl (g:=fun _ => 4) (fun p hp => ((mem_blocks W).mp hp).rows)]
  simp [mul_comm]

theorem cols_packed (ht : Ternary W) : (colCover W).card=4*(blocks W).card := by
  unfold colCover
  rw [card_biUnion (col_disjoint W ht)]
  rw [sum_congr rfl (g:=fun _ => 4) (fun p hp => ((mem_blocks W).mp hp).cols)]
  simp [mul_comm]

theorem remainder_bound (ht : Ternary W) :
    (n:ℤ)-4*((blocks W).card:ℤ)≤17*energy W := by
  have hs : (rowCover W)ᶜ ⊆ exceptionalRows W := by
    intro r hr
    by_contra he
    obtain ⟨R,C,hrR,h⟩ := pristine_block ht (pristine_of_outside W he)
    exact (mem_compl.mp hr) (mem_biUnion.mpr ⟨(R,C),(mem_blocks W).mpr h,hrR⟩)
  have hr := rows_packed W ht
  have hle := card_le_card hs
  rw [card_compl,Fintype.card_fin,hr] at hle
  have ha := card_le_univ (rowCover W)
  rw [Fintype.card_fin,hr] at ha
  have hz : (n:ℤ)-4*((blocks W).card:ℤ)≤((exceptionalRows W).card:ℤ) := by omega
  exact hz.trans (exceptional_count W ht)

#print axioms WeighingMatrix.ThreeStability.rows_packed
#print axioms WeighingMatrix.ThreeStability.cols_packed
#print axioms WeighingMatrix.ThreeStability.remainder_bound

end WeighingMatrix.ThreeStability
