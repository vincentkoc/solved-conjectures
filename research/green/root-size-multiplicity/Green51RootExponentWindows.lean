import Green51BinaryRootLadders
import Green51RootSizeReadouts
import Green51VariableGraphDomains

/-! # Separating the two exponent families before the last extension -/

open scoped Pointwise

namespace Green51NestedRootSizes

def exponent {m : ℕ} (i : Fin m × Bool) : ℕ :=
  if i.2 then 5*(m-1-i.1.val)+2 else 5*i.1.val

theorem exponent_injective (m : ℕ) : Function.Injective (exponent (m:=m)) := by
  rintro ⟨⟨t,ht⟩,b⟩ ⟨⟨s,hs⟩,e⟩ eq
  cases b <;> cases e <;> simp [exponent] at eq ⊢ <;> omega

theorem exponent_lt {m : ℕ} (i : Fin m × Bool) : exponent i < 5*m := by
  obtain ⟨⟨t,ht⟩,b⟩ := i
  cases b <;> simp [exponent] <;> omega

theorem complement_exponent {m : ℕ} (i : Fin m × Bool) :
    exponent i + exponent (i.1,!i.2) = 5*m-3 := by
  obtain ⟨⟨t,ht⟩,b⟩ := i
  cases b <;> simp [exponent] <;> omega

end Green51NestedRootSizes

#print axioms Green51NestedRootSizes.exponent
#print axioms Green51NestedRootSizes.exponent_injective
#print axioms Green51NestedRootSizes.exponent_lt
#print axioms Green51NestedRootSizes.complement_exponent
