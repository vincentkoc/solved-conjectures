import Erdos722SubfieldLineAdditivity

/-! An additive operator preserving each individual direction over a
proper subfield acts by a single scalar. -/
namespace Erdos722.SublinePencils
variable {K : Type*} [Field K]

theorem scalar_on_complement {E : Subfield K} (D : K → K)
    (add : ∀ x y,D (x+y)=D x+D y) (ray : ∀ x : K,∃ a : E,D x=(a:K)*x)
    (c : E) (one : D 1=c) {x : K} (hx : x∉E) : D x=(c:K)*x := by
  obtain ⟨b,hb⟩ := ray x
  obtain ⟨d,hd⟩ := ray (x+1)
  rw [add,hb,one] at hd
  have eq : b=d := by
    by_contra ne
    apply hx
    have hn : (b:K)-d≠0 := sub_ne_zero.mpr (fun h ↦ ne (Subtype.ext h))
    have calc' : x=((d-c)/(b-d) : E) := by
      push_cast
      field_simp
      linear_combination hd
    exact calc' ▸ Subtype.coe_prop _
  subst d
  have bc : (b:K)=c := by linear_combination -hd
  simpa only [bc] using hb

theorem scalar_on_all {E : Subfield K} (hE : E≠⊤) (D : K → K)
    (add : ∀ x y,D (x+y)=D x+D y) (ray : ∀ x : K,∃ a : E,D x=(a:K)*x) :
    ∃ c : E,∀ x : K,D x=(c:K)*x := by
  obtain ⟨c,hc⟩ := ray 1
  rw [mul_one] at hc
  have outside {x : K} (h : x∉E) := scalar_on_complement D add ray c hc h
  obtain ⟨t,ht⟩ : ∃ t : K,t∉E := by
    by_contra! h
    exact hE (eq_top_iff.mpr fun z _ ↦ h z)
  refine ⟨c,fun x ↦ ?_⟩
  by_cases hx : x∈E
  · have miss : x+t∉E := fun h ↦ ht (by simpa using E.sub_mem h hx)
    have eq := outside miss
    rw [add,outside ht] at eq
    linear_combination eq
  · exact outside hx

#print axioms scalar_on_complement
#print axioms scalar_on_all
end Erdos722.SublinePencils
