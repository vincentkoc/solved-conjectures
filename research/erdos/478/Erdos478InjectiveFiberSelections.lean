import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A subset on which a map is injective is specified by its image and
one representative in each occupied fiber. -/
namespace Erdos478.BirthdayBounds
open Finset
open scoped Classical
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (V : Finset α) (f : α → β) (A : Finset β)

def fiber (b : β) := V.filter fun x ↦ f x=b
noncomputable def sections := V.powerset.filter fun J : Finset α ↦ Set.InjOn f (J : Set α) ∧ J.image f=A

def selected (c : (y : A) → fiber V f y.val) := univ.image fun y : A ↦ (c y).val

theorem selected_spec (c : (y : A) → fiber V f y.val) :
    selected V f A c∈sections V f A := by
  have label (y : A) : f (c y).val=y.val := (mem_filter.mp (c y).property).2
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (c y).property).1
  · rintro x hx z hz eq
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    have same : y=w := Subtype.ext ((label y).symm.trans (eq.trans (label w)))
    exact congrArg (fun p : A ↦ (c p).val) same
  · ext b
    constructor
    · intro hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      rw [label];exact y.property
    · intro hb
      let y : A := ⟨b,hb⟩
      exact mem_image.mpr ⟨_,mem_image.mpr ⟨y,mem_univ _,rfl⟩,label y⟩

theorem representative_count : (sections V f A).card=∏ b∈A,(fiber V f b).card := by
  classical
  let select (c : (y : A) → fiber V f y.val) : sections V f A := ⟨_,selected_spec V f A c⟩
  have label (c : (y : A) → fiber V f y.val) (y : A) : f (c y).val=y.val := (mem_filter.mp (c y).property).2
  have inj : Function.Injective select := by
    intro c d eq
    have eqv : selected V f A c=selected V f A d := congrArg Subtype.val eq
    funext y
    have h : (c y).val∈selected V f A d := eqv ▸ mem_image.mpr ⟨y,mem_univ _,rfl⟩
    obtain ⟨z,_,w⟩ := mem_image.mp h
    have same : z=y := Subtype.ext ((label d z).symm.trans ((congrArg f w).trans (label c y)))
    exact Subtype.ext (same ▸ w.symm)
  have sur : Function.Surjective select := by
    rintro ⟨J,hJ⟩
    obtain ⟨sub,injJ,imageJ⟩ := mem_filter.mp hJ
    have ex (y : A) : ∃ x∈J,f x=y.val := mem_image.mp (imageJ ▸ y.property)
    choose pick member value using ex
    let c (y : A) : fiber V f y.val := ⟨pick y,mem_filter.mpr ⟨(mem_powerset.mp sub) (member y),value y⟩⟩
    refine ⟨c,Subtype.ext ?_⟩
    change selected V f A c=J
    ext x
    constructor
    · intro hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact member y
    · intro hx
      let y : A := ⟨f x,imageJ ▸ mem_image_of_mem f hx⟩
      exact mem_image.mpr ⟨y,mem_univ _,injJ (member y) hx (value y)⟩
  have card := (Fintype.card_congr (Equiv.ofBijective select ⟨inj,sur⟩)).symm
  rw [←Finset.prod_coe_sort A (fun b ↦ (fiber V f b).card)]
  simpa only [Fintype.card_pi,Fintype.card_coe] using card

#print axioms fiber
#print axioms sections
#print axioms selected
#print axioms selected_spec
#print axioms representative_count
end Erdos478.BirthdayBounds
