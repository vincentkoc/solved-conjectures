import Green33TranslateOverlap

/-! Sparse reflection centers have a label with at most one partner
when all nonzero translation overlaps of the factor are small. -/
namespace Green33SparseReflection
open Finset Green33TranslateOverlap Green33ReflectionRigidity Green33Multiplicity
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem scarce_partner (C T:Finset G) (size:T.card.choose 2*maxDifference C<C.card) :
    ∃ c∈C,(T.filter (fun t=>t-c∈C)).card≤1 := by
  by_contra! many
  have total: (∑ c∈C,(T.filter (fun t=>t-c∈C)).card)=∑ t∈T,reps C t:=by
    simp only [←card_reflectedPart,reflectedPart,card_filter]
    rw [sum_comm]
  have low:=sum_le_sum (s:=C) (f:=fun _=>2) (g:=fun c=>(T.filter (fun t=>t-c∈C)).card)
    (fun c hc=>show 2≤_ from many c hc)
  rw [total] at low
  have high:=reflection_mass C T
  simp only [sum_const,smul_eq_mul] at low
  omega

/-- All centers that can pair with this label coincide, including the
vacuous possibility of no partner in the specified center set. -/
theorem scarce_center (C T:Finset G) (size:T.card.choose 2*maxDifference C<C.card) :
    ∃ c∈C,∃ t:G,∀ u∈T,u-c∈C → u=t := by
  obtain ⟨c,hc,le⟩:=scarce_partner C T size
  let U:=T.filter (fun t=>t-c∈C)
  by_cases some:U.Nonempty
  · obtain ⟨t,ht⟩:=some
    exact ⟨c,hc,t,fun u hu pos=>card_le_one_iff.mp le (mem_filter.mpr ⟨hu,pos⟩) ht⟩
  exact ⟨c,hc,0,fun u hu pos=>False.elim (some ⟨u,mem_filter.mpr ⟨hu,pos⟩⟩)⟩

#print axioms scarce_partner
#print axioms scarce_center
end Green33SparseReflection
