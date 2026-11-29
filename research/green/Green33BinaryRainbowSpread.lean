import Green33BinarySpreadLines

/-! A coloured binary two-basis lifts without increasing its normalized size
when the colours can be refined to cover a field's direction pencil. -/

open Finset
open scoped Classical

namespace Green33BinaryDirections

variable {H K I : Type*} [AddCommGroup H] [Field K] [Fintype K]

def Rainbow (S : Finset H) (color : H → I) : Prop :=
  ∀ z : H, z≠0 → ∃ a∈S, ∃ b∈S, color a≠color b ∧ a+b=z

noncomputable def spread (S : Finset H) (dir : H→Option K) : Finset (H×(K×K)) :=
  (S ×ˢ (univ : Finset K)).image (fun z => (z.1,arm (dir z.1) z.2))

omit [AddCommGroup H] in
theorem mem_spread {S : Finset H} {d : H→Option K} {a : H} (ha : a∈S) (t : K) :
    (a,arm (d a) t)∈spread S d := mem_image.mpr ⟨(a,t),mem_product.mpr ⟨ha,mem_univ _⟩,rfl⟩

omit [AddCommGroup H] in
theorem spread_size (S : Finset H) (d : H→Option K) :
    (spread S d).card=S.card*Fintype.card K := by
  have inj : Function.Injective (fun z : H×K => (z.1,arm (d z.1) z.2)) := by
    rintro ⟨a,x⟩ ⟨b,y⟩ eq
    obtain rfl : a=b := congrArg Prod.fst eq
    exact Prod.ext rfl (arm_inj (d a) (congrArg Prod.snd eq))
  rw [spread,card_image_of_injective _ inj,card_product,card_univ]

noncomputable def splitColor (c : H→I) (d : H→Option K) (z : H×(K×K)) : I ⊕ Option K :=
  if z.2=0 then Sum.inl (c z.1) else Sum.inr (d z.1)

/-- The zero points retain their original colours. Nonzero points get their
line's direction in a disjoint palette. This costs only c+q+1 colours. -/
theorem rainbow_spread (two : ∀ h : H,h+h=0) {S : Finset H} {c : H→I} {d : H→Option K}
    (different : Rainbow S c) (refined : ∀ a∈S,∀ b∈S,c a≠c b → d a≠d b)
    (all : ∀ m, ∃ a∈S,d a=m) : Rainbow (spread S d) (splitColor c d) := by
  classical
  rintro ⟨h,v⟩ nonzero
  by_cases h0 : h=0
  · subst h
    have nz : v≠0 := fun e => nonzero (Prod.ext rfl e)
    obtain ⟨m,t,ht⟩ := on_arm v
    obtain ⟨a,ha,dv⟩ := all m
    have zv : arm (d a) t=v := dv ▸ ht
    refine ⟨_,mem_spread ha 0,_,mem_spread ha t,?_,?_⟩
    · simp [splitColor,zv,nz]
    · exact Prod.ext (two a) (by simp [zv])
  · obtain ⟨a,ha,b,hb,ab,sum⟩ := different h h0
    have dis := refined a ha b hb ab
    obtain ⟨s,t,rep⟩ := cross_arms dis v
    refine ⟨_,mem_spread ha s,_,mem_spread hb t,?_,Prod.ext sum rep⟩
    by_cases u : arm (d a) s=0 <;> by_cases w : arm (d b) t=0 <;> simp [splitColor,u,w,ab,dis]

end Green33BinaryDirections

#print axioms Green33BinaryDirections.spread_size
#print axioms Green33BinaryDirections.rainbow_spread
