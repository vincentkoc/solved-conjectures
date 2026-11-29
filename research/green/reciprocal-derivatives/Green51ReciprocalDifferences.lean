import Green51ArtinSchreierLabels

/-! # Derivatives of three scalar multiples of inversion cover the field -/

open scoped Pointwise

namespace Green51ReciprocalLabels

variable {K : Type*} [Field K] [Module (ZMod 2) K]

theorem reciprocal_difference {a b y : K} (ha : a≠0) (hb : b≠0) (hy : y≠0)
    (inside : a/(b*y)∈(artinSchreier K).range) :
    ∃ x : K, a/x + a/(x+y) = b := by
  obtain ⟨t,ht⟩ := AddMonoidHom.mem_range.mp inside
  change t^2+t=a/(b*y) at ht
  have key : b*y*(t*(t+1))=a := by
    rw [show t*(t+1)=t^2+t by ring,ht]
    field_simp
  have prod : t*(t+1)≠0 := by intro bad; rw [bad,mul_zero] at key; exact ha key.symm
  have nt := left_ne_zero_of_mul prod
  have ns := right_ne_zero_of_mul prod
  refine ⟨y*t,?_⟩
  rw [show y*t+y=y*(t+1) by ring]
  calc
    _ = a*((t+1)+t)/(y*(t*(t+1))) := by field_simp [hy,nt,ns]
    _ = b := by
      rw [show (t+1)+t=1 by rw [add_right_comm,ZModModule.add_self,zero_add],mul_one,
        div_eq_iff (mul_ne_zero hy prod)]
      rw [←mul_assoc]
      exact key.symm

theorem three_derivatives [Finite K] {s b y : K} (ns : s≠0) (one : s≠1) (hb : b≠0) (hy : y≠0) :
    ∃ a : K, (a=1 ∨ a=s ∨ a=1+s) ∧ ∃ x : K, a/x + a/(x+y)=b := by
  have both : 1+s≠0 := by rw [ne_eq,add_eq_zero_iff_eq_neg,ZModModule.neg_eq_self]; exact one.symm
  rcases one_of_three (1/(b*y)) (s/(b*y)) with h|h|h
  · exact ⟨1,Or.inl rfl,reciprocal_difference one_ne_zero hb hy h⟩
  · exact ⟨s,Or.inr (Or.inl rfl),reciprocal_difference ns hb hy h⟩
  · rw [←add_div] at h
    exact ⟨1+s,Or.inr (Or.inr rfl),reciprocal_difference both hb hy h⟩

end Green51ReciprocalLabels

#print axioms Green51ReciprocalLabels.reciprocal_difference
#print axioms Green51ReciprocalLabels.three_derivatives
