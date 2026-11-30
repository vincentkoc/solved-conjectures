import Green36MixedEquationTransfer

/-! # Unique pair sums are invariant under negating one finite summand -/

open Finset
open scoped Classical Pointwise

namespace Green36DiagonalSignChange

variable {H : Type*} [AddCommGroup H]

def Unique (A B : Finset H) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, a+b=c+d → a=c ∧ b=d

theorem count (A B : Finset H) : (A+B).card = A.card*B.card ↔ Unique A B := by
  let f := fun p : H × H => p.1 + p.2
  have eq : (A ×ˢ B).image f = A+B := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨a,b⟩,hm,rfl⟩ := mem_image.mp hx
      exact mem_add.mpr ⟨a,(mem_product.mp hm).1,b,(mem_product.mp hm).2,rfl⟩
    · intro hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
      exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
  rw [←eq,←card_product,card_image_iff]
  constructor
  · intro inj a ha b hb c hc d hd h
    have pp : (a,b)=(c,d) := inj (mem_product.mpr ⟨ha,hb⟩) (mem_product.mpr ⟨hc,hd⟩) h
    exact ⟨congrArg Prod.fst pp,congrArg Prod.snd pp⟩
  · intro uniq p hp q hq eq
    obtain ⟨a,b⟩ := mem_product.mp hp
    obtain ⟨c,d⟩ := mem_product.mp hq
    obtain ⟨x,y⟩ := uniq p.1 a p.2 b q.1 c q.2 d eq
    exact Prod.ext x y

theorem change (A B : Finset H) (u : Unique A B) : Unique A (-B) := by
  intro a ha b hb c hc d hd eq
  have bB : -b ∈ B := by simpa using hb
  have dB : -d ∈ B := by simpa using hd
  have eq' : a + -d = c + -b := Green36MixedEquationTransfer.cross eq
  obtain ⟨x,y⟩ := u a ha (-d) dB c hc (-b) bB eq'
  exact ⟨x,neg_injective y.symm⟩

theorem diagonal_iff (A B : Finset H) :
    (A+B).card=A.card*B.card ↔ (A + -B).card=A.card*(-B).card := by
  rw [count,count]
  exact ⟨change A B,fun h => by simpa using change A (-B) h⟩

#print axioms count
#print axioms change
#print axioms diagonal_iff

end Green36DiagonalSignChange
