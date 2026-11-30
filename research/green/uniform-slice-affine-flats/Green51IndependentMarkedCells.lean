import Green51MarkedCellPairs
import Green51IndependentRowBlocks

/-! # Separating crowded cells from individually observed sums -/

open scoped Pointwise

open Finset Green51RectangularGraphFlats
namespace Green51UniformSliceFlatLaw
open scoped Classical
variable {I L Y : Type*} [Fintype I] [Fintype L] [AddCommGroup L] [DecidableEq L] [Fintype Y] [DecidableEq Y]

noncomputable def cell_cover (I : Type*) [Fintype I] (c : Y) (T : Finset L) : Finset (I→L→Y) :=
  univ.filter fun f => T ⊆ univ.biUnion fun i => cell_sums c (f i)

theorem crowded_or_single (c : Y) (T : Finset L) (r t : ℕ) (room : r*r^2+t ≤ T.card) :
    cell_cover I c T ⊆ many_sites I (marked_at_least c r) 1 ∪
       (many_sites I (marked_at_least c 3) r ∪ many_marks I (cell_sums c) T t) := by
  classical
  intro f hf
  by_cases big : ∃ i, f i ∈ marked_at_least c r
  · obtain ⟨i,hi⟩ := big
    apply mem_union_left
    simp only [many_sites,mem_filter,mem_univ,true_and]
    exact card_pos.mpr ⟨i,by simpa only [mem_filter,mem_univ,true_and] using hi⟩
  apply mem_union_right
  by_cases many : f ∈ many_sites I (marked_at_least c 3) r
  · exact mem_union_left _ many
  apply mem_union_right
  have upper (i : I) : (cell_sums c (f i)).card ≤ r^2 := by
    have lt : (marked c (f i)).card < r := by
      by_contra! h
      exact big ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    exact (cell_sums_card c (f i)).trans ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left lt.le _))
  have few : (multiple_sites (cell_sums c) f).card ≤ r := by
    by_contra! gt
    apply many
    simp only [many_sites,mem_filter,mem_univ,true_and]
    apply gt.le.trans (card_le_card ?_)
    intro i hi
    simp only [marked_at_least,mem_filter,mem_univ,true_and]
    exact multiple_implies_three (mem_filter.mp hi).2
  obtain ⟨S,hS,ok⟩ := covered_subfamily (cell_sums c) f T r (r^2) t (mem_filter.mp hf).2 upper few room
  simpa only [many_marks,mem_biUnion] using (show ∃ P∈T.powersetCard t, f∈hits I (mark_label (cell_sums c)) (P.image some) from ⟨S,hS,ok⟩)

end Green51UniformSliceFlatLaw

#print axioms Green51UniformSliceFlatLaw.cell_cover
#print axioms Green51UniformSliceFlatLaw.crowded_or_single
