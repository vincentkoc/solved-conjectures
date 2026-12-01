import WeighingThreeLocalFrame

/-! Isolation of the four-row component around a pristine row. -/

set_option pp.fullNames true

namespace WeighingMatrix.ThreeStability

open Finset

variable {n : ℕ} {W : Square n}

structure IsolatedBlock (W : Square n) (R C : Finset (Fin n)) : Prop where
  rows : R.card=4
  cols : C.card=4
  clean : ∀ i∈R,Clean W i
  inside : ∀ i∈R,support W i ⊆ C
  outside : ∀ j∈C,support W.transpose j ⊆ R

theorem frame_fourth {r u v w a b c d : Fin n} (ht : Ternary W)
    (h : Frame W r u v w a b c d) : support W.transpose d ⊆ {r,u,v,w} := by
  intro t ht'
  by_contra hout
  have htu : u≠t := by rintro rfl; exact hout (by simp)
  have hd := row_col.mp ht'
  have ha : a∉support W t := by
    intro ht''
    have hm := row_col.mpr ht''
    rw [h.colA] at hm
    simp only [mem_insert,mem_singleton] at hm hout
    tauto
  have hb : b∉support W t := by
    intro ht''
    have hm := row_col.mpr ht''
    rw [h.colB] at hm
    simp only [mem_insert,mem_singleton] at hm hout
    tauto
  have hi : support W u ∩ support W t={d} := by
    rw [h.rowU]
    ext j
    simp only [mem_inter,mem_insert,mem_singleton]
    grind
  have htwo := intersection_two ht h.cleanU htu (show (support W u ∩ support W t).Nonempty by simp [hi])
  simp [hi] at htwo

theorem pristine_block (ht : Ternary W) {r : Fin n} (hr : Pristine W r) :
    ∃ R C,r∈R ∧ IsolatedBlock W R C := by
  obtain ⟨u,v,w,a,b,c,d,h⟩ := frame_exists ht hr
  refine ⟨{r,u,v,w},{a,b,c,d},by simp,h.rows,h.cols,?_,?_,?_⟩
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact h.cleanR
    · exact h.cleanU
    · exact h.cleanV
    · exact h.cleanW
  · intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi ⊢
    rcases hi with rfl|rfl|rfl|rfl
    all_goals simp only [h.rowR,h.rowU,h.rowV,h.rowW,mem_insert,mem_singleton] at hj
    all_goals tauto
  · intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · simp [h.colA,insert_subset_iff]
    · simp [h.colB,insert_subset_iff]
    · simp [h.colC,insert_subset_iff]
    · exact frame_fourth ht h

#print axioms WeighingMatrix.ThreeStability.pristine_block

end WeighingMatrix.ThreeStability
