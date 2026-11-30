import Green51StarWeightedBudget

/-! # Exact occupancy cost of each private parity coordinate -/

open scoped Pointwise

open Finset Green51SixBlocks Green51PartialMatchings
open scoped BigOperators Classical
namespace Green51MatchingParityExtremum

def penalty (H : Finset Edge) : ℚ := 6/7 - (1-bias H)/2

theorem penalty_nonneg (H : Finset Edge) : 0 ≤ penalty H := by
  unfold penalty
  by_cases h : H.Nonempty
  · linarith [(bias_bounds H h).1]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,bias_empty]
    norm_num

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
def privateCost (Z : Finset β) (Q : ι → Edge → Finset β) (b : ι) : ℚ :=
  ∑ z ∈ exclusive Z Q b, penalty (marked Q b z)

private theorem private_at (Z : Finset β) (Q : ι → Edge → Finset β) {b : ι} {z : β}
    (h : z ∈ exclusive Z Q b) :
    z ∉ shared Z Q ∧ occupancy Q z + penalty (marked Q b z) = 6/7 := by
  obtain ⟨_,_,own⟩ := mem_filter.mp h
  constructor
  · intro hs
    obtain ⟨i,j,ne,⟨e,he⟩,⟨f,hf⟩⟩ := (mem_filter.mp hs).2
    by_cases eq : i=b
    · exact own j (eq ▸ ne.symm) f hf
    · exact own i eq e he
  · have other (c : ι) (ne : c ≠ b) : marked Q c z = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr (fun e he => own c ne e (mem_filter.mp he).2)
    have ha := occupancy_identity Q z
    rw [prod_eq_single b (fun c _ ne => by rw [other c ne,bias_empty]) (by simp)] at ha
    unfold penalty
    linarith

theorem private_penalty_balance (Z : Finset β) (Q : ι → Edge → Finset β)
    (sub : ∀ b e, Q b e ⊆ Z) (grow : Expands Q) :
    18/7 * (Fintype.card ι : ℚ) + ∑ b, privateCost Z Q b ≤
      6/7 * (Z.card : ℚ) - 6/49 * ((shared Z Q).card : ℚ) := by
  classical
  let w (b : ι) (z : β) : ℚ := if z∈exclusive Z Q b then penalty (marked Q b z) else 0
  have line (z : β) : occupancy Q z + ∑ b, w b z ≤
      6/7 - 6/49 * (if z∈shared Z Q then (1:ℚ) else 0) := by
    by_cases hit : ∃ b, z∈exclusive Z Q b
    · obtain ⟨b,hb⟩ := hit
      have other (i : ι) (ne : i≠b) : z∉exclusive Z Q i := by
        intro hi
        obtain ⟨e,he⟩ := (mem_filter.mp hi).2.1
        exact (mem_filter.mp hb).2.2 i ne e he
      rw [sum_eq_single b (fun i _ ne => by simp [w,other i ne]) (by simp)]
      obtain ⟨ns,eq⟩ := private_at Z Q hb
      simpa only [w,if_pos hb,if_neg ns,mul_zero,sub_zero] using eq.le
    · push_neg at hit
      simpa [w,hit] using occupancy_cap Z Q z
  have total := sum_le_sum (fun z (_ : z∈Z) => line z)
  have sep (b : ι) : (∑ z∈Z, w b z) = privateCost Z Q b := by
    change (∑ z∈Z, if z∈exclusive Z Q b then _ else _) = _
    rw [← sum_filter]
    simp only [filter_mem_eq_inter,inter_eq_right.mpr (show exclusive Z Q b ⊆ Z from filter_subset _ _)]
    rfl
  rw [sum_add_distrib,sum_comm (s:=Z) (t:=univ)] at total
  simp only [sep,sum_sub_distrib,←mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr (show shared Z Q ⊆ Z from filter_subset _ _),sum_const,nsmul_eq_mul] at total
  linarith [expected_input Z Q sub grow]

end Green51MatchingParityExtremum

#print axioms Green51MatchingParityExtremum.penalty_nonneg
#print axioms Green51MatchingParityExtremum.private_penalty_balance
