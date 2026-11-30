import Mathlib

/-! # A finite coupling for draws conditioned to avoid a label -/

open scoped Pointwise

open Finset
namespace Green51RectangularGraphFlats
open scoped Classical
variable {I A L : Type*} [Fintype I] [Fintype A] [DecidableEq L]

noncomputable def restrict_letter (R : Finset A) : (A×↥R) ≃ (↥R×A) where
  toFun p := if h : p.1∈R then (⟨p.1,h⟩,p.2.val) else (p.2,p.1)
  invFun p := if h : p.2∈R then (p.1.val,⟨p.2,h⟩) else (p.2,p.1)
  left_inv := by
    rintro ⟨a,b⟩
    by_cases h : a∈R <;> simp [h,b.property]
  right_inv := by
    rintro ⟨b,a⟩
    by_cases h : a∈R <;> simp [h,b.property]

noncomputable def restrict_words (R : Finset A) : ((I→A)×(I→↥R)) ≃ ((I→↥R)×(I→A)) where
  toFun p := (fun i => ((restrict_letter R) (p.1 i,p.2 i)).1,fun i => ((restrict_letter R) (p.1 i,p.2 i)).2)
  invFun p := (fun i => ((restrict_letter R).symm (p.1 i,p.2 i)).1,fun i => ((restrict_letter R).symm (p.1 i,p.2 i)).2)
  left_inv p := by apply Prod.ext <;> funext i <;> simp
  right_inv p := by apply Prod.ext <;> funext i <;> simp

theorem keeps_letter (R : Finset A) (p : (I→A)×(I→↥R)) {i : I} (h : p.1 i∈R) :
    (((restrict_words R p).1 i):A)=p.1 i := by simp [restrict_words,restrict_letter,h]

noncomputable def hits (I : Type*) [Fintype I] (g : A→L) (T : Finset L) : Finset (I→A) :=
  univ.filter fun f => T⊆univ.image fun i => g (f i)

theorem restriction_count (g : A→L) (R : Finset A) (T : Finset L) (keep : ∀ a, g a∈T → a∈R) :
    (hits I g T).card*R.card^Fintype.card I ≤ (hits I (fun a : ↥R => g a.val) T).card*Fintype.card A^Fintype.card I := by
  classical
  let D := (hits I g T)×ˢ(univ:Finset (I→↥R))
  let H := (hits I (fun a : ↥R => g a.val) T)×ˢ(univ:Finset (I→A))
  have sub : D.map (restrict_words R).toEmbedding ⊆ H := by
    intro p hp
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hp
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
    intro z hz
    have hit := (mem_filter.mp (mem_product.mp hw).1).2 hz
    obtain ⟨i,_,hi⟩ := mem_image.mp hit
    exact mem_image.mpr ⟨i,mem_univ _,by
      change g (((restrict_words R w).1 i):A)=z
      rw [keeps_letter R w (keep _ (hi ▸ hz))]
      exact hi⟩
  simpa [D,H,Fintype.card_fun] using card_le_card sub

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.restrict_letter
#print axioms Green51RectangularGraphFlats.restrict_words
#print axioms Green51RectangularGraphFlats.keeps_letter
#print axioms Green51RectangularGraphFlats.hits
#print axioms Green51RectangularGraphFlats.restriction_count
