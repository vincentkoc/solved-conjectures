import Erdos722AffineFrameWalkComponents

/-! A scalar has product length at most n if it is a sum of n products
from the two fields. Zero products supply unused summands. -/
namespace Erdos722.PencilDistances
open CompositumPencils
variable {K : Type*} [Field K]

inductive ProductSum (E F : Subfield K) : ℕ → K → Prop
  | nil : ProductSum E F 0 0
  | add {n z a b} : ProductSum E F n z → a∈E → b∈F → ProductSum E F (n+1) (z+a*b)

theorem ProductSum.pad {E F : Subfield K} {n : ℕ} {z : K} (h : ProductSum E F n z) :
    ProductSum E F (n+1) z := by simpa using h.add E.zero_mem F.zero_mem

theorem product_absorb (E F : Subfield K) {w a : K} (h : directionProduct E F w)
    (ha : a∈E ∨ a∈F) : ∃ e∈E,∃ f∈F,w*a=e*f := by
  obtain ⟨e,he,_,f,hf,_,rfl⟩ := h
  rcases ha with ha|ha
  · exact ⟨e*a,E.mul_mem he ha,f,hf,by ring⟩
  · exact ⟨e,he,f*a,F.mul_mem hf ha,mul_assoc ..⟩

theorem at_zero (E F : Subfield K) (z : K) : ProductSum E F 0 z ↔ z=0 := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .nil

theorem at_one (E F : Subfield K) (z : K) : ProductSum E F 1 z ↔ ∃ a∈E,∃ b∈F,z=a*b := by
  constructor
  · intro h
    cases h with
    | add hz ha hb =>
      rw [(at_zero E F _).mp hz,zero_add]
      exact ⟨_,ha,_,hb,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    simpa using (ProductSum.nil (E:=E) (F:=F)).add ha hb

end Erdos722.PencilDistances

#print axioms Erdos722.PencilDistances.ProductSum
#print axioms Erdos722.PencilDistances.ProductSum.pad
#print axioms Erdos722.PencilDistances.product_absorb
#print axioms Erdos722.PencilDistances.at_zero
#print axioms Erdos722.PencilDistances.at_one
