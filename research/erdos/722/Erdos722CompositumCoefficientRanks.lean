import Erdos722ProductSumFiltration
import Mathlib.SetTheory.Cardinal.Finite

/-! If the compositum has quadratic degree over the second field, any
element outside that field gives two coordinates. Both coordinate terms
are pure products when the chosen element lies in the first field. -/
namespace Erdos722.PencilDistances
variable {K : Type*} [Field K] (E F : Subfield K)

def pairValue (θ : E) (s : F × F) : ↥(E⊔F) :=
  ⟨(s.1:K)+(θ:K)*(s.2:K),(E⊔F).add_mem ((show F≤E⊔F from le_sup_right) s.1.property)
    ((E⊔F).mul_mem ((show E≤E⊔F from le_sup_left) θ.property)
      ((show F≤E⊔F from le_sup_right) s.2.property))⟩

theorem pair_injective (θ : E) (outside : (θ:K)∉F) : Function.Injective (pairValue E F θ) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  have same : (a:K)+(θ:K)*(b:K)=(c:K)+(θ:K)*(d:K) := congrArg Subtype.val eq
  by_cases bd : (b:K)=(d:K)
  · have ac : (a:K)=(c:K) := by rw [bd] at same;exact add_right_cancel same
    exact Prod.ext (Subtype.ext ac) (Subtype.ext bd)
  · have diff := sub_ne_zero.mpr bd
    have id : (θ:K)=((c:K)-a)/((b:K)-d) := (eq_div_iff diff).mpr (by linear_combination same)
    exact (outside (id ▸ F.div_mem (F.sub_mem c.property a.property) (F.sub_mem b.property d.property))).elim

theorem two_coordinates [Finite K] (size : Nat.card (↥(E⊔F))=(Nat.card F)^2) :
    ∃ θ : E,(θ:K)∉F ∧ Function.Bijective (pairValue E F θ) := by
  have one : 1<Nat.card F := by
    let := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have outside : ¬E≤F := by
    intro sub
    rw [sup_eq_right.mpr sub] at size
    nlinarith
  obtain ⟨θ,he,hf⟩ := Set.not_subset.mp outside
  refine ⟨⟨θ,he⟩,hf,(Nat.bijective_iff_injective_and_card _).mpr ⟨pair_injective E F _ hf,?_⟩⟩
  rw [Nat.card_prod,size,pow_two]

theorem product_length_two [Finite K] (size : Nat.card (↥(E⊔F))=(Nat.card F)^2)
    (z : K) (mem : z∈E⊔F) : ProductSum E F 2 z := by
  obtain ⟨θ,_,_,surj⟩ := two_coordinates E F size
  obtain ⟨⟨a,b⟩,eq⟩ := surj ⟨z,mem⟩
  have rep : (a:K)+(θ:K)*(b:K)=z := congrArg Subtype.val eq
  rw [←rep]
  simpa only [zero_add,one_mul] using ((ProductSum.nil (E:=E) (F:=F)).add E.one_mem a.property).add θ.property b.property

end Erdos722.PencilDistances

#print axioms Erdos722.PencilDistances.pairValue
#print axioms Erdos722.PencilDistances.pair_injective
#print axioms Erdos722.PencilDistances.two_coordinates
#print axioms Erdos722.PencilDistances.product_length_two
