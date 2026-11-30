import Green51GraphDirectionPairs
import Green51GraphOutputOccupancy

/-! # Independent outputs on the pairs of a fixed difference -/

open scoped Pointwise

open Finset
namespace Green51TypicalGraphDoubles
open scoped Classical Pointwise
variable {P X Y : Type*} [Fintype P] [Fintype X] [AddCommGroup X] [Module (ZMod 2) X]
  [Fintype Y] [AddCommGroup Y] [DecidableEq Y]

noncomputable def row_values (f : X → Y) (a : X) := univ.image fun x => f x+f (x+a)

noncomputable def paired_words (E : (P × Bool) ≃ X) : (X → Y) ≃ ((P → Y) × (P → Y)) where
  toFun f := (fun i => f (E (i,false)),fun i => f (E (i,false))+f (E (i,true)))
  invFun p x := if (E.symm x).2 then p.2 (E.symm x).1-p.1 (E.symm x).1 else p.1 (E.symm x).1
  left_inv f := by
    funext x
    obtain ⟨⟨i,b⟩,rfl⟩ := E.surjective x
    cases b <;> simp
  right_inv p := by
    apply Prod.ext <;> funext i <;> simp

theorem row_as_image {a : X} (E : (P × Bool) ≃ X) (step : ∀ i, E (i,true)=E (i,false)+a)
    (f : X → Y) : row_values f a = univ.image ((paired_words E f).2) := by
  ext y
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    obtain ⟨⟨i,b⟩,rfl⟩ := E.surjective x
    refine mem_image.mpr ⟨i,mem_univ _,?_⟩
    change f (E (i,false))+f (E (i,true))=_
    cases b
    · rw [step i]
    · rw [step i,add_assoc,ZModModule.add_self,add_zero,add_comm]
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨E (i,false),mem_univ _,by change _=f (E (i,false))+f (E (i,true));rw [step i]⟩

theorem row_sum {a : X} (E : (P × Bool) ≃ X) (step : ∀ i, E (i,true)=E (i,false)+a)
    (Φ : Finset Y → ℝ) : (∑ f : X → Y, Φ (row_values f a)) =
      (Fintype.card Y^Fintype.card P:ℕ)*∑ g : P → Y, Φ (univ.image g) := by
  calc
    _ = ∑ f : X → Y, Φ (univ.image ((paired_words E f).2)) :=
      sum_congr rfl fun f _ => congrArg Φ (row_as_image E step f)
    _ = ∑ p : (P → Y) × (P → Y), Φ (univ.image p.2) :=
      (paired_words E).sum_comp (fun p => Φ (univ.image p.2))
    _ = _ := by rw [Fintype.sum_prod_type];simp [Fintype.card_fun]

end Green51TypicalGraphDoubles

#print axioms Green51TypicalGraphDoubles.row_values
#print axioms Green51TypicalGraphDoubles.paired_words
#print axioms Green51TypicalGraphDoubles.row_as_image
#print axioms Green51TypicalGraphDoubles.row_sum
