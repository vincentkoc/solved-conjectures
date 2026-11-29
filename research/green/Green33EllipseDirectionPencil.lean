import Green33NormOneSecants

/-! The q+1 affine directions of an anisotropic conic are exactly its norm-one labels. -/

open QuadraticAlgebra

namespace Green33NormOne

variable {F : Type*} [Field F] (D : F) [Fact (∀ r : F, r^2 ≠ D + 0*r)]

abbrev Plane := QuadraticAlgebra F D 0

/-- Two nonzero vectors have the same label exactly when their determinant vanishes. -/
theorem label_eq_iff (odd : (2:F)≠0) {v w : Plane D} (hv : v≠0) (hw : w≠0) :
    directionLabel v=directionLabel w ↔ v.re*w.im=v.im*w.re := by
  rw [directionLabel,directionLabel,div_eq_div_iff (star_ne_zero.mpr hv) (star_ne_zero.mpr hw)]
  simp only [neg_mul,neg_inj]
  constructor
  · intro h
    have hi := congrArg QuadraticAlgebra.im h
    simp at hi
    apply mul_left_cancel₀ odd
    linear_combination -hi
  · intro h
    apply QuadraticAlgebra.ext
    · simp
      ring
    · simp
      linear_combination -2*h

def vector : Option F → Plane D
  | none => ⟨0,1⟩
  | some m => ⟨1,m⟩

omit [Fact (∀ r : F, r^2 ≠ D + 0*r)] in
private theorem vector_ne_zero (m : Option F) : vector D m≠0 := by
  cases m <;> simp [vector,QuadraticAlgebra.ext_iff]

def pencil (m : Option F) : unitary (Plane D) :=
  ⟨directionLabel (vector D m),label_mem (vector_ne_zero D m)⟩

theorem pencil_injective (odd : (2:F)≠0) : Function.Injective (pencil D) := by
  intro s t h
  have det := (label_eq_iff D odd (vector_ne_zero D s) (vector_ne_zero D t)).mp
    (congrArg Subtype.val h)
  cases s <;> cases t <;> simp_all [vector]

/-- Every vector direction occurs exactly once in the projective slope pencil. -/
theorem pencil_represents (odd : (2:F)≠0) {v : Plane D} (hv : v≠0) :
    ∃ m : Option F, (pencil D m : Plane D)=directionLabel v := by
  by_cases h : v.re=0
  · refine ⟨none,(label_eq_iff D odd (vector_ne_zero D none) hv).mpr ?_⟩
    simp [vector,h]
  · refine ⟨some (v.im/v.re),(label_eq_iff D odd (vector_ne_zero D _) hv).mpr ?_⟩
    simp [vector,h]

theorem pencil_surjective (odd : (2:F)≠0) : Function.Surjective (pencil D) := by
  intro u
  by_cases h : (u:Plane D)=1
  · let w := vector D none
    have skew : star w = -w := by ext <;> simp [w,vector]
    obtain ⟨m,hm⟩ := pencil_represents D odd (vector_ne_zero D none)
    exact ⟨m,Subtype.ext (hm.trans ((label_of_skew (vector_ne_zero D none) skew).trans h.symm))⟩
  · obtain ⟨m,hm⟩ := pencil_represents D odd (sub_ne_zero.mpr (Ne.symm h))
    exact ⟨m,Subtype.ext (hm.trans (label_of_difference u h))⟩

noncomputable def pencilEquiv (odd : (2:F)≠0) : Option F ≃ unitary (Plane D) :=
  Equiv.ofBijective (pencil D) ⟨pencil_injective D odd,pencil_surjective D odd⟩

end Green33NormOne

#print axioms Green33NormOne.label_eq_iff
#print axioms Green33NormOne.pencil_injective
#print axioms Green33NormOne.pencil_represents
#print axioms Green33NormOne.pencil_surjective
