import Green39AffineSliceExtensions

/-! # Rooting a translation-invariant uniform slice at an occupied point -/

open Finset Green39SliceExtensions
open scoped Classical Pointwise

namespace Green39TranslationRooting

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def shift (z : G) (A : Finset G) := A.image fun a => a+z

private theorem shifted {z a : G} {A : Finset G} : a ∈ shift z A ↔ a-z ∈ A := by
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := mem_image.mp h
    simpa using hb
  · intro h
    exact mem_image.mpr ⟨a-z,h,sub_add_cancel ..⟩

private theorem undo (z : G) (A : Finset G) : shift (-z) (shift z A) = A := by
  ext x
  simp only [shifted, sub_neg_eq_add, add_sub_cancel_right]

private theorem card_shift (z : G) (A : Finset G) : (shift z A).card = A.card :=
  card_image_of_injective _ (add_left_injective z)

theorem root_count [Fintype G] (P : Finset G → Prop) (k : ℕ)
    (invariant : ∀ z A, P A → P (shift z A)) :
    (good P k).card * k = Fintype.card G * (good (fun A => P A ∧ 0∈A) k).card := by
  let R := fun (A : Finset G) (a : G) => a∈A
  apply card_mul_eq_card_mul (s:=good P k) (t:=univ) R
  · intro A ha
    have eq : (univ : Finset G).bipartiteAbove R A=A := by ext x; simp [bipartiteAbove,R]
    rw [eq,(mem_good.mp ha).1]
  · intro x _
    have inv (A : Finset G) : shift x (shift (-x) A)=A := by simpa using undo (-x) A
    apply card_bij (fun A _ => shift (-x) A)
    · intro A ha
      obtain ⟨hA,hx⟩ := mem_filter.mp ha
      obtain ⟨sz,ok⟩ := mem_good.mp hA
      refine mem_good.mpr ⟨(card_shift ..).trans sz, invariant _ _ ok, shifted.mpr ?_⟩
      simpa [R] using hx
    · intro A ha B hb eq
      simpa only [inv] using congrArg (shift x) eq
    · intro A ha
      obtain ⟨sz,ok,zero⟩ := mem_good.mp ha
      refine ⟨shift x A,mem_filter.mpr ⟨mem_good.mpr ⟨(card_shift ..).trans sz,invariant _ _ ok⟩,?_⟩,undo x A⟩
      exact shifted.mpr (by simpa using zero)

#print axioms root_count

end Green39TranslationRooting
