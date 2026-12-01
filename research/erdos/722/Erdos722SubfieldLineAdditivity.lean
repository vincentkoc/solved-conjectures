import Erdos722ParallelSubfieldLines

/-! A normalized bijection preserving all affine lines over a proper subfield
of order greater than two is additive, including on dependent directions. -/
namespace Erdos722.SublinePencils
open Set
variable {K : Type*} [Field K]

theorem axis_nested {E : Subfield K} {x z : K} (hz : z∈axis E 0 x) :
    axis E 0 z ⊆ axis E 0 x := by
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,rfl⟩ := hz
  exact ⟨a*b,by simp [mul_assoc]⟩

theorem outside_axis {E : Subfield K} (hE : E≠⊤) {x : K} (hx : x≠0) :
    ∃ t : K,t∉axis E 0 x := by
  obtain ⟨u,hu⟩ : ∃ u : K,u∉E := by
    by_contra! h
    exact hE (eq_top_iff.mpr fun z _ ↦ h z)
  refine ⟨u*x,?_⟩
  rintro ⟨a,ha⟩
  rw [zero_add] at ha
  exact hu ((mul_right_cancel₀ hx ha) ▸ a.property)

theorem normalized_add {E : Subfield K} (hE : E≠⊤) (c : E) (hc : c≠0) (h₁ : c≠1)
    {f : Equiv.Perm K} (hf : preservesLines E f) (h0 : f 0=0) (x y : K) :
    f (x+y)=f x+f y := by
  by_cases hx : x=0
  · simp [hx,h0]
  by_cases hy : y∈axis E 0 x
  · obtain ⟨t,ht⟩ := outside_axis hE hx
    obtain ⟨b,hb⟩ := (show y∈axis E 0 x from hy)
    rw [zero_add] at hb
    have hxy : x+y∈axis E 0 x := ⟨1+b,by rw [hb]; push_cast; ring⟩
    have ht' : y+t∉axis E 0 x := by
      rintro ⟨a,ha⟩
      apply ht
      refine ⟨a-b,?_⟩
      push_cast
      linear_combination ha-hb
    have h₁' := independent_add c hc h₁ hf h0 (fun h ↦ ht (axis_nested hxy h))
    have h₂ := independent_add c hc h₁ hf h0 (fun h ↦ ht (axis_nested hy h))
    have h₃ := independent_add c hc h₁ hf h0 ht'
    rw [add_comm t (x+y),add_assoc] at h₁'
    rw [add_comm t y] at h₂
    rw [add_comm (y+t) x] at h₃
    linear_combination -h₁' + h₂ + h₃
  · simpa only [add_comm y x,add_comm (f y) (f x)] using independent_add c hc h₁ hf h0 hy

#print axioms axis_nested
#print axioms outside_axis
#print axioms normalized_add
end Erdos722.SublinePencils
