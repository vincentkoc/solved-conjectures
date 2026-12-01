import Erdos478InjectiveFiberSelections
import Erdos478ExtremalFiberPolynomial

/-! The exact sample count on the original vertex set is a coefficient
of the residue-fiber polynomial, including unused labels of size zero. -/
namespace Erdos478.BirthdayBounds
open Finset Polynomial
open scoped Classical Polynomial
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (V : Finset α) (f : α → β) (B : Finset β)

noncomputable def collisionFree (h : ℕ) := (V.powersetCard h).filter fun J : Finset α ↦ Set.InjOn f (J : Set α)
def histogram := B.val.map fun y ↦ (fiber V f y).card

theorem free_sections (covers : ∀ x∈V,f x∈B) (h : ℕ) :
    (collisionFree V f h).card=∑ A∈B.powersetCard h,∏ y∈A,(fiber V f y).card := by
  have into : Set.MapsTo (fun J : Finset α ↦ J.image f) (collisionFree V f h) (B.powersetCard h) := by
    intro J hJ
    obtain ⟨j,inj⟩ := mem_filter.mp hJ
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp j
    exact mem_powersetCard.mpr ⟨fun y hy ↦ by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact covers x (sub hx),(card_image_of_injOn inj).trans sz⟩
  rw [card_eq_sum_card_fiberwise into]
  apply sum_congr rfl
  intro A ha
  rw [←representative_count]
  congr 1
  ext J
  simp only [collisionFree,sections,mem_filter,mem_powerset,mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨j,_⟩,hj⟩,eq⟩
    exact ⟨j,hj,eq⟩
  · rintro ⟨j,hj,eq⟩
    exact ⟨⟨⟨j,(card_image_of_injOn hj).symm.trans ((congrArg card eq).trans (mem_powersetCard.mp ha).2)⟩,hj⟩,eq⟩

omit [DecidableEq α] in
theorem histogram_coeff (h : ℕ) : (enumerator (histogram V f B)).coeff h=
    ∑ A∈B.powersetCard h,∏ y∈A,(fiber V f y).card := by
  let n (y : β) := (fiber V f y).card
  simp only [enumerator,histogram,Multiset.map_map]
  change (∏ y∈B,factor (n y)).coeff h=_
  have expand : (∏ y∈B,factor (n y))=∑ A∈B.powerset,((∏ y∈A,n y : ℕ) : ℕ[X])*X^A.card := by
    simp only [factor,add_comm (1 : ℕ[X]),prod_add,prod_const,one_pow,mul_one,prod_mul_distrib,Nat.cast_prod]
  rw [expand,finsetSum_coeff,powersetCard_eq_filter,sum_filter]
  apply sum_congr rfl
  intro A _
  rw [coeff_natCast_mul,coeff_X_pow,Nat.cast_id]
  by_cases eq : A.card=h <;> simp [eq,Ne.symm,n]

theorem exact_sample_polynomial (covers : ∀ x∈V,f x∈B) (h : ℕ) :
    (collisionFree V f h).card=(enumerator (histogram V f B)).coeff h :=
  (free_sections V f B covers h).trans (histogram_coeff V f B h).symm

omit [DecidableEq α] in
theorem histogram_totals (covers : ∀ x∈V,f x∈B) :
    (histogram V f B).card=B.card ∧ (histogram V f B).sum=V.card := by
  refine ⟨Multiset.card_map ..,?_⟩
  change ∑ y∈B,(V.filter fun x ↦ f x=y).card=V.card
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem covers]

#print axioms collisionFree
#print axioms histogram
#print axioms free_sections
#print axioms histogram_coeff
#print axioms exact_sample_polynomial
#print axioms histogram_totals
end Erdos478.BirthdayBounds
