import Green51SharedMatchingProducts

/-! # The occupancy loss of shared coordinates without a full star pair -/

open scoped Pointwise

open Finset Green51SixBlocks Green51PartialMatchings Green51MatchingParityExtremum
open scoped BigOperators Classical
namespace Green51SharedMarkStability

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
noncomputable def inefficient (Z : Finset β) (Q : ι → Edge → Finset β) : Finset β :=
  (shared Z Q).filter fun z => ¬ Special (fun i => marked Q i z)

theorem refined_cap (Z : Finset β) (Q : ι → Edge → Finset β) (z : β) :
    occupancy Q z ≤ 6/7 - 6/49 * (if z∈shared Z Q then 1 else 0) -
      (if z∈inefficient Z Q then 1 else 0)/49 := by
  by_cases bad : z∈inefficient Z Q
  · obtain ⟨sharedHere,no⟩ := mem_filter.mp bad
    obtain ⟨i,j,ij,⟨e,hi⟩,⟨f,hj⟩⟩ := (mem_filter.mp sharedHere).2
    have bound := nonspecial_product (fun b => marked Q b z) ij
      ⟨e,mem_filter.mpr ⟨mem_univ _,hi⟩⟩ ⟨f,mem_filter.mpr ⟨mem_univ _,hj⟩⟩ no
    rw [if_pos bad,if_pos sharedHere]
    linarith [occupancy_identity Q z]
  · simpa only [if_neg bad,zero_div,sub_zero] using occupancy_cap Z Q z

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

theorem refined_balance (Z : Finset β) (Q : ι → Edge → Finset β)
    (sub : ∀ b e, Q b e ⊆ Z) (grow : Expands Q) :
    18/7 * (Fintype.card ι : ℚ) + ∑ b, privateCost Z Q b ≤
      6/7 * (Z.card : ℚ) - 6/49 * ((shared Z Q).card : ℚ) - ((inefficient Z Q).card:ℚ)/49 := by
  classical
  let w (b : ι) (z : β) : ℚ := if z∈exclusive Z Q b then penalty (marked Q b z) else 0
  have line (z : β) : occupancy Q z + ∑ b, w b z ≤
      6/7 - 6/49 * (if z∈shared Z Q then (1:ℚ) else 0) - (if z∈inefficient Z Q then (1:ℚ) else 0)/49 := by
    by_cases hit : ∃ b, z∈exclusive Z Q b
    · obtain ⟨b,hb⟩ := hit
      have other (i : ι) (ne : i≠b) : z∉exclusive Z Q i := by
        intro hi
        obtain ⟨e,he⟩ := (mem_filter.mp hi).2.1
        exact (mem_filter.mp hb).2.2 i ne e he
      rw [sum_eq_single b (fun i _ ne => by simp [w,other i ne]) (by simp)]
      obtain ⟨ns,eq⟩ := private_at Z Q hb
      have nb : z∉inefficient Z Q := fun h => ns ((mem_filter.mp h).1)
      simpa only [w,if_pos hb,if_neg ns,if_neg nb,mul_zero,sub_zero,zero_div] using eq.le
    · push_neg at hit
      simpa [w,hit] using refined_cap Z Q z
  have total := sum_le_sum (fun z (_ : z∈Z) => line z)
  have sep (b : ι) : (∑ z∈Z, w b z) = privateCost Z Q b := by
    change (∑ z∈Z, if z∈exclusive Z Q b then _ else _) = _
    rw [← sum_filter]
    simp only [filter_mem_eq_inter,inter_eq_right.mpr (show exclusive Z Q b ⊆ Z from filter_subset _ _)]
    rfl
  rw [sum_add_distrib,sum_comm (s:=Z) (t:=univ)] at total
  simp only [sep,sum_sub_distrib,←mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr (show shared Z Q ⊆ Z from filter_subset _ _),
    inter_eq_right.mpr (show inefficient Z Q ⊆ Z from (filter_subset _ _).trans (filter_subset _ _)),←sum_div,sum_const,nsmul_eq_mul] at total
  linarith [expected_input Z Q sub grow]


theorem scaled_balance (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e,Q b e⊆Z) (grow : Expands Q) :
    21*(Fintype.card ι:ℚ)+((shared Z Q).card:ℚ)+(49/6)*(∑ b,privateCost Z Q b)+
      ((inefficient Z Q).card:ℚ)/6 ≤ 7*(Z.card:ℚ) := by
  linarith [refined_balance Z Q sub grow]

end Green51SharedMarkStability

#print axioms Green51SharedMarkStability.refined_cap
#print axioms Green51SharedMarkStability.refined_balance
#print axioms Green51SharedMarkStability.scaled_balance
