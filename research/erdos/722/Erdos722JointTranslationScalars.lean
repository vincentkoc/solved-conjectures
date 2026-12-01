import Erdos722TwoFieldFrameWalks

/-! Scalars preserving all reachable translations form a subfield of the
finite ambient field. It contains both source fields, hence their join. -/
namespace Erdos722.CompositumPencils
variable {K : Type*} [Field K] [Fintype K] (E F : Subfield K)

def stabilizes (a : K) : Prop := ∀ b : K,shifts E F b → shifts E F (a*b)

omit [Fintype K] in
theorem stable_mul {a b : K} (ha : stabilizes E F a) (hb : stabilizes E F b) :
    stabilizes E F (a*b) := fun c hc ↦ by simpa only [mul_assoc] using ha _ (hb _ hc)

omit [Fintype K] in
theorem stable_one : stabilizes E F 1 := fun b hb ↦ by simpa using hb

omit [Fintype K] in
theorem stable_pow {a : K} (ha : stabilizes E F a) (n : ℕ) : stabilizes E F (a^n) := by
  induction n with
  | zero => simpa only [pow_zero] using stable_one E F
  | succ n ih => simpa only [pow_succ] using stable_mul E F ih ha

def translationField : Subfield K where
  carrier := {a | stabilizes E F a}
  zero_mem' := fun b _ ↦ by simpa using shift_zero E F
  one_mem' := stable_one E F
  add_mem' := by
    intro a b ha hb z hz
    simpa only [add_mul] using shift_add (ha z hz) (hb z hz)
  neg_mem' := by
    intro a ha z hz
    simpa using shift_scalar (Or.inl (E.neg_mem E.one_mem)) (ha z hz)
  mul_mem' := stable_mul E F
  inv_mem' := by
    intro a ha
    by_cases h : a=0
    · subst a
      intro b _
      simpa using shift_zero E F
    have size := Fintype.one_lt_card (α:=K)
    have pow := FiniteField.pow_card_sub_one_eq_one a h
    rw [show Fintype.card K-1=Fintype.card K-2+1 by omega,pow_succ] at pow
    have eq : a^(Fintype.card K-2)=a⁻¹ := by simpa only [mul_assoc,mul_inv_cancel₀ h,mul_one,one_mul] using congrArg (fun z : K ↦ z*a⁻¹) pow
    rw [←eq]
    exact stable_pow E F ha _

theorem join_shifts {a : K} (ha : a∈E⊔F) : shifts E F a := by
  have sub : E⊔F≤translationField E F := sup_le
    (fun _ h ↦ fun _ ht ↦ shift_scalar (Or.inl h) ht)
    (fun _ h ↦ fun _ ht ↦ shift_scalar (Or.inr h) ht)
  simpa only [mul_one] using sub ha 1 (shift_one E F)

end Erdos722.CompositumPencils

#print axioms Erdos722.CompositumPencils.stabilizes
#print axioms Erdos722.CompositumPencils.stable_mul
#print axioms Erdos722.CompositumPencils.stable_one
#print axioms Erdos722.CompositumPencils.stable_pow
#print axioms Erdos722.CompositumPencils.translationField
#print axioms Erdos722.CompositumPencils.join_shifts
