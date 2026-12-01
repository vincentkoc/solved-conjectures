import Erdos722AffineSubfieldTransport
import Mathlib.Tactic.LinearCombination

/-! Normalized line permutations preserve the parallelogram of any two
independent directions. -/
namespace Erdos722.SublinePencils
open Set
variable {K : Type*} [Field K]

theorem miss_direction {E : Subfield K} {x y : K} (hx : x∉axis E 0 y) :
    Disjoint (line E x (x+y)) (line E 0 y) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨a,ha⟩ ⟨b,hb⟩
  apply hx
  refine ⟨b-a,?_⟩
  simp only [add_sub_cancel_left,sub_zero,zero_add] at ha hb
  push_cast
  linear_combination hb-ha

theorem independent_reverse {E : Subfield K} {x y : K} (hx : x∉axis E 0 y) (hy : y≠0) :
    y∉axis E 0 x := by
  rintro ⟨a,ha⟩
  rw [zero_add] at ha
  have ne : (a:K)≠0 := fun hz ↦ hy (by simpa [hz] using ha)
  apply hx
  exact ⟨a⁻¹,by simp [ha,ne]⟩

theorem parallel_image {E : Subfield K} (c : E) (hc : c≠0) (h₁ : c≠1)
    {f : Equiv.Perm K} (hf : preservesLines E f) (h0 : f 0=0) {x y : K}
    (hx : x∉axis E 0 y) : f (x+y)∈axis E (f x) (f y) := by
  have hp : x+y∈flat E 0 (x-0) (y-0) := ⟨1,1,by simp⟩
  have image := (triangle_transport c hc h₁ hf 0 x y (x+y)).mp hp
  rw [h0,sub_zero,sub_zero] at image
  have dis := disjoint_transport hf (miss_direction hx)
  rw [h0] at dis
  exact parallel_in_flat E image dis

theorem independent_add {E : Subfield K} (c : E) (hc : c≠0) (h₁ : c≠1)
    {f : Equiv.Perm K} (hf : preservesLines E f) (h0 : f 0=0) {x y : K}
    (hx : x∉axis E 0 y) : f (x+y)=f x+f y := by
  by_cases hy : y=0
  · simp [hy,h0]
  have rev := independent_reverse hx hy
  obtain ⟨a,ha⟩ := parallel_image c hc h₁ hf h0 hx
  obtain ⟨b,hb⟩ := parallel_image c hc h₁ hf h0 rev
  rw [add_comm y x] at hb
  by_cases one : b=1
  · simpa [one,add_comm] using hb
  have miss : f x∉axis E 0 (f y) := by
    intro h
    apply hx
    have eq := hf 0 y x
    simpa [line] using eq.mpr (by simpa [line,h0] using h)
  exfalso
  apply miss
  refine ⟨(1-a)/(1-b),?_⟩
  have ne : (1-(b:K))≠0 := sub_ne_zero.mpr (fun he ↦ one (Subtype.ext he.symm))
  push_cast
  field_simp
  linear_combination hb-ha

#print axioms miss_direction
#print axioms independent_reverse
#print axioms parallel_image
#print axioms independent_add
end Erdos722.SublinePencils
