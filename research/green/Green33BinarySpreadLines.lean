import Green33BinaryParabolaChords

/-! The q+1 one-dimensional subspaces in a two-dimensional field plane. -/

namespace Green33BinaryDirections

variable {K : Type*} [Field K]

def arm : Option K → K → K×K
  | none,t => (0,t)
  | some m,t => (t,m*t)

theorem arm_inj (m : Option K) : Function.Injective (arm m) := by
  cases m with
  | none => exact fun _ _ h => congrArg Prod.snd h
  | some m => exact fun _ _ h => congrArg Prod.fst h

@[simp] theorem arm_zero (m : Option K) : arm m 0=0 := by cases m <;> simp [arm]

theorem on_arm (v : K×K) : ∃ m t, arm m t=v := by
  by_cases h : v.1=0
  · exact ⟨none,v.2,Prod.ext h.symm rfl⟩
  · exact ⟨some (v.2/v.1),v.1,Prod.ext rfl (div_mul_cancel₀ _ h)⟩

/-- Every vector splits between any two different lines of the pencil. -/
theorem cross_arms {i j : Option K} (ne : i≠j) (v : K×K) :
    ∃ s t, arm i s+arm j t=v := by
  rcases i with _|a <;> rcases j with _|b
  · contradiction
  · exact ⟨v.2-b*v.1,v.1,Prod.ext (zero_add _) (sub_add_cancel ..)⟩
  · exact ⟨v.1,v.2-a*v.1,Prod.ext (add_zero _) (add_sub_cancel ..)⟩
  · have ab : a≠b := fun e => ne (congrArg some e)
    let s := (v.2-b*v.1)/(a-b)
    have eq : (a-b)*s=v.2-b*v.1 := by dsimp [s];field_simp
    refine ⟨s,v.1-s,Prod.ext (add_sub_cancel ..) ?_⟩
    change a*s+b*(v.1-s)=v.2
    linear_combination eq

end Green33BinaryDirections

#print axioms Green33BinaryDirections.on_arm
#print axioms Green33BinaryDirections.cross_arms
