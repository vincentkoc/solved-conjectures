import Green91ResidualStarScores

/-! # Incidence counts for the queried and residual parts of the complete graph -/

open Finset SimpleGraph Green91ResidualStarScores Green91UniformGraphCube Green91EdgeCutCoordinates
open scoped Classical

namespace Green91ExposedStarDegrees

variable {n : ℕ}

theorem full_star (v : Fin n) : (star (edges n) v).card + 1 = n := by
  classical
  have hcard : (univ.erase v).card = (star (edges n) v).card := by
    apply Finset.card_bij (fun w _ => s(v,w))
    · intro w hw
      exact mem_filter.2 ⟨pair_mem.2 (mem_erase.1 hw).1.symm,Sym2.mem_mk_left _ _⟩
    · intro x _ y _ h; exact Sym2.congr_right.1 h
    · intro e he
      obtain ⟨hE,hv⟩ := mem_filter.1 he
      have hn : ¬e.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeFinset hE
      exact ⟨Sym2.Mem.other hv,mem_erase.2 ⟨Sym2.other_ne hn hv,mem_univ _⟩,Sym2.other_spec hv⟩
  rw [← hcard,Finset.card_erase_add_one (mem_univ v)]
  simp

theorem remaining_star (Q : Finset (Sym2 (Fin n))) (hq : Q ⊆ edges n) (v : Fin n) :
    (star (edges n \ Q) v).card + (star Q v).card + 1 = n := by
  have hu : star (edges n \ Q) v ∪ star Q v = star (edges n) v := by
    ext e
    simp only [Green91ResidualStarScores.star,mem_filter,mem_union,mem_sdiff]
    grind
  have hd : Disjoint (star (edges n \ Q) v) (star Q v) :=
    Finset.disjoint_left.2 fun _ h j => (mem_sdiff.1 (mem_filter.1 h).1).2 (mem_filter.1 j).1
  rw [← Finset.card_union_of_disjoint hd,hu,full_star]

theorem incidence_sum (Q : Finset (Sym2 (Fin n))) (hq : Q ⊆ edges n) :
    ∑ v, (star Q v).card = 2*Q.card := by
  classical
  have count (e : Sym2 (Fin n)) (he : e ∈ Q) :
      (∑ v : Fin n, if v ∈ e then (1:ℕ) else 0) = 2 := by
    have h := Sym2.card_toFinset_of_not_isDiag e (SimpleGraph.not_isDiag_of_mem_edgeFinset (hq he))
    have H : univ.filter (fun v : Fin n => v ∈ e) = e.toFinset := by ext v; simp
    rw [Finset.sum_boole,H,h]
    norm_num
  have deg (v : Fin n) : (star Q v).card = ∑ e ∈ Q, if v ∈ e then (1:ℕ) else 0 := by
    simp [Green91ResidualStarScores.star,Finset.sum_boole]
  simp_rw [deg]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _e ∈ Q, (2:ℕ) := Finset.sum_congr rfl count
    _ = _ := by simp [mul_comm]

#print axioms remaining_star
#print axioms incidence_sum
end Green91ExposedStarDegrees
