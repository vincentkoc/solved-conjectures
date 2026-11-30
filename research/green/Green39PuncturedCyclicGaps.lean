import Green39ConsecutiveGapWindows
import Green39PuncturedProgressionMarks
import Green39HoleGapMarginal
import Green39CompositionSlack

/-! # A damaged interval fails exactly when a pair of consecutive gaps detects a vacancy -/

open Finset Green39OccupiedCuts Green39ConsecutiveGapWindows Green39CyclicMarkCharts
open Green39DirectedGapMarks Green39GapConditioning Green39PuncturedProgressionMarks
open Green39HoleGapMarginal
open scoped Classical Pointwise

namespace Green39PuncturedCyclicGaps

variable {p : ℕ} [NeZero p]

omit [NeZero p] in
private theorem gap_mark (A : Finset (ZMod p)) (a : ZMod p) (m : ℕ) :
    Green39DirectedGapMarks.mark A a 1 m ↔ a∈A ∧ forward A a m := by
  apply and_congr_right
  intro _
  constructor
  · intro dis j pos bound ha
    apply disjoint_left.mp dis ha
    refine mem_image.mpr ⟨j-1, mem_range.mpr (by omega),?_⟩
    simp [Nat.sub_add_cancel pos]
  · intro clean
    apply disjoint_left.mpr
    intro x hx hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    exact clean (j+1) (by omega) (mem_range.mp hj) (by simpa only [one_mul] using hx)

theorem vacancy (c : Composition p) {m t : ℕ} (inside : t < m) (room : m < p) :
    samples c+(progression 1 m).erase (t:ZMod p) ≠ univ ↔
      ∃ i : Fin c.length, m < c.blocksFun i ∨
        (m-1-t < c.blocksFun i ∧ t < c.blocksFun (finRotate _ i)) := by
  have kp : 0 < c.length := c.length_pos_iff.mpr (NeZero.pos p)
  have present : (samples c).Nonempty := ⟨_,occupied c ⟨0,kp⟩⟩
  rw [one_hole _ present inside room]
  constructor
  · rintro (⟨a, markA⟩ | ⟨a, hit⟩)
    · obtain ⟨mem, clear⟩ := (gap_mark _ _ _).mp markA
      obtain ⟨i, _, rfl⟩ := mem_image.mp mem
      exact ⟨i,Or.inl ((right_gap c i m).mp clear)⟩
    · obtain ⟨mem,clear⟩ := hit
      obtain ⟨u,_,rfl⟩ := mem_image.mp mem
      obtain ⟨i,rfl⟩ := (finRotate c.length).surjective u
      rw [← end_cut] at clear
      exact ⟨i,Or.inr ((at_end c i _ _).mp clear)⟩
  · rintro ⟨i,long|hole⟩
    · left
      exact ⟨_,(gap_mark _ _ _).mpr ⟨occupied c i,(right_gap c i _).mpr long⟩⟩
    · right
      refine ⟨atCut c ((i:ℕ)+1), ?_, (at_end c i _ _).mpr hole⟩
      rw [end_cut]
      exact occupied c _

theorem empty_sites (c : Composition p) {m t : ℕ} (inside : t < m) (room : m < p) :
    samples c+(progression 1 m).erase (t:ZMod p) ≠ univ ↔
      ∃ i : Fin c.length, obstruction m t ((Green39CompositionSlack.encode c rfl).1 i)
        ((Green39CompositionSlack.encode c rfl).1 (finRotate _ i)) := by
  rw [vacancy c inside room]
  apply exists_congr
  intro i
  have := c.one_le_blocksFun i
  have := c.one_le_blocksFun (finRotate _ i)
  simp only [obstruction, Green39CompositionSlack.encode_apply, Green39CompositionSlack.gap,
    Fin.cast_refl, id_eq]
  omega

theorem indexed {k : ℕ} (c : Composition p) (length : c.length=k)
    {m t : ℕ} (inside : t < m) (room : m < p) :
    samples c+(progression 1 m).erase (t:ZMod p) ≠ univ ↔
      ∃ i : Fin k, obstruction m t ((Green39CompositionSlack.encode c length).1 i)
        ((Green39CompositionSlack.encode c length).1 (finRotate _ i)) := by
  subst k
  exact empty_sites c inside room

#print axioms indexed
#print axioms vacancy
#print axioms empty_sites

end Green39PuncturedCyclicGaps
