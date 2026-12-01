import Green100DifferenceLabels

/-! The total number of successor defects of the difference labels equals
the number of failed additive tests of the conjugated cyclic shift. -/

open Finset Green100DifferenceLabels Green100CyclicTranslationDefects

namespace Green100ShiftAdditivityTests

variable {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def failures (σ : G → G) : Finset (G×G) :=
  open Classical in univ.filter (fun uv => σ (uv.1+uv.2)≠σ uv.1+σ uv.2)

def parameter (f : ZMod n ≃ G) : (ZMod n × ZMod n) ≃ (G×G) where
  toFun hx := (f hx.2,f (hx.2+hx.1)-f hx.2)
  invFun uv := (f.symm (uv.1+uv.2)-f.symm uv.1,f.symm uv.1)
  left_inv := by
    rintro ⟨h,x⟩
    simp [show ∀ a b : G,a+(b-a)=b by intros; abel]
  right_inv := by
    rintro ⟨u,v⟩
    simp [show ∀ a b : ZMod n,a+(b-a)=b by intros; abel]

theorem rejects (f : ZMod n ≃ G) :
    ∑ h,(defects (label f h)).card=(failures (shift f)).card := by
  classical
  let B : Finset (ZMod n × ZMod n) := univ.filter (fun hx =>
    label f hx.1 (hx.2+1)≠label f hx.1 hx.2+1)
  have count : B.card=∑ h,(defects (label f h)).card := by
    simp only [B,defects,card_filter,Fintype.sum_prod_type]
  rw [←count]
  apply card_equiv (parameter f)
  rintro ⟨h,x⟩
  simp only [B,failures,mem_filter,mem_univ,true_and,parameter,Equiv.coe_fn_mk,defect_iff]

theorem energy_test (hn : 1<n) (f : ZMod n ≃ G) :
    ∑ h,∑ y,(fibre (label f h) y).card^2 ≤ n*(failures (shift f)).card := by
  rw [← rejects, mul_sum]
  exact sum_le_sum (fun h _ => collision_bound hn f h)

end Green100ShiftAdditivityTests
