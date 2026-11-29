import Green53PolynomialColours

/-! # Selecting a nonzero directional derivative of a Boolean polynomial -/

open scoped Pointwise

open Green53PolynomialColours
open scoped Classical
namespace Green53CommonShiftSpace

variable {U : Type*} [AddCommGroup U]
local notation "F" => ZMod 2

def changes (f : U → F) (a : U) : Prop := ∃ x,f (x+a)≠f x
def working (f : U → F) : Prop := ∃ x,f x≠f 0

noncomputable def step (f : U → F) (a : U) : U → F :=
  if changes f a then fwdDiff a f else f

noncomputable def budget (f : U → F) (d : ℕ) (a : U) : ℕ := if changes f a then d-1 else d

theorem change_exists {f : U → F} (w : working f) : ∃ a,changes f a := by
  obtain ⟨a,h⟩ := w
  exact ⟨a,0,by simpa using h⟩

theorem step_hit {f : U → F} (hit : ∃ x,f x≠0) (a : U) : ∃ x,step f a x≠0 := by
  classical
  by_cases h : changes f a
  · obtain ⟨x,hx⟩ := h
    exact ⟨x,by simpa [step,if_pos (show changes f a from ⟨x,hx⟩),fwdDiff,sub_ne_zero] using hx⟩
  · simpa [step,h] using hit

theorem step_degree {f : U → F} {d : ℕ} (deg : Degree d f) (a : U) :
    Degree (budget f d a) (step f a) := by
  classical
  by_cases h : changes f a
  · cases d with
    | zero =>
      obtain ⟨x,hx⟩ := h
      exact False.elim (hx ((deg (x+a)).trans (deg x).symm))
    | succ d => simpa [budget,step,h] using deg a
  · simpa [budget,step,h] using deg

end Green53CommonShiftSpace

#print axioms Green53CommonShiftSpace.changes
#print axioms Green53CommonShiftSpace.working
#print axioms Green53CommonShiftSpace.step
#print axioms Green53CommonShiftSpace.budget
#print axioms Green53CommonShiftSpace.change_exists
#print axioms Green53CommonShiftSpace.step_hit
#print axioms Green53CommonShiftSpace.step_degree
