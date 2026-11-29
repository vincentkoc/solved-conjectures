import Green53OneMissingValue

/-! # Exact common difference set of the triangular extension -/

open scoped Pointwise

namespace Green53QuadraticProfiles

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

def common_directions (f : U → V) : Set U :=
  {h | ∀ x, ∃ b, f b=f x ∧ f (b+h)=f x}

theorem selector_common_iff (f : U → V) (p : F × (V × U)) :
    p ∈ common_directions (selector_map f) ↔
      p.1=0 ∧ p.2.2 ∈ common_directions f ∧ ∃ x, f x + f (x+p.2.2)=p.2.1 := by
  rcases p with ⟨a,b,h⟩
  constructor
  · intro common
    obtain ⟨⟨c,t,x⟩,hc,hp⟩ := common (0,0,0)
    have c0 : c=0 := congrArg Prod.fst hc
    have ac : c+a=0 := congrArg Prod.fst hp
    have ha : a=0 := by simpa [c0] using ac
    subst a
    refine ⟨rfl,?_,?_⟩
    · intro x₀
      obtain ⟨⟨c,t,x⟩,hc,hp⟩ := common (0,0,x₀)
      have c0 : c=0 := congrArg Prod.fst hc
      exact ⟨x,by simpa [selector_map,c0] using congrArg Prod.snd hc,
        by simpa [selector_map,c0] using congrArg Prod.snd hp⟩
    · obtain ⟨⟨c,t,x⟩,hc,hp⟩ := common (1,0,0)
      have c1 : c=1 := congrArg Prod.fst hc
      have e₁ : f x + t=f 0 := by simpa [selector_map,c1] using congrArg Prod.snd hc
      have e₂ : f (x+h)+(t+b)=f 0 := by simpa [selector_map,c1] using congrArg Prod.snd hp
      exact ⟨x,by linear_combination (norm := abel) e₁ - e₂ +
        ZModModule.add_self (f (x+h))⟩
  · rintro ⟨ha,common,⟨x,hx⟩⟩
    change a=0 at ha
    subst a
    change f x + f (x+h)=b at hx
    rintro ⟨c,t,z⟩
    rcases (show ∀ a : F, a=0 ∨ a=1 from by decide) c with rfl | rfl
    · obtain ⟨v,hv,hh⟩ := common z
      refine ⟨(0,0,v),?_,?_⟩ <;> simp [selector_map,hv,hh]
    · let t' := f z + t - f x
      refine ⟨(1,t',x),?_,?_⟩
      · refine Prod.ext ?_ ?_
        · rfl
        · change f x + (1:F) • t' = f z + (1:F) • t
          simp only [t',one_smul];abel
      · refine Prod.ext (by simp [selector_map]) ?_
        change f (x+h) + ((1:F)+0) • (t'+b) = f z + (1:F) • t
        simp only [add_zero,one_smul,t']
        linear_combination (norm := abel) hx + ZModModule.add_self b - ZModModule.add_self (f x)

theorem selector_common_zero (f : U → V) (triv : common_directions f ⊆ {0}) :
    common_directions (selector_map f) ⊆ {0} := by
  rintro ⟨a,b,h⟩ hh
  obtain ⟨ha,hc,⟨x,hx⟩⟩ := (selector_common_iff f _).mp hh
  have eq' : h=0 := triv hc
  change a=0 at ha
  change f x+f (x+h)=b at hx
  rw [eq',add_zero,ZModModule.add_self] at hx
  simp [ha,hx.symm,eq']

end Green53QuadraticProfiles

#print axioms Green53QuadraticProfiles.common_directions
#print axioms Green53QuadraticProfiles.selector_common_iff
#print axioms Green53QuadraticProfiles.selector_common_zero
