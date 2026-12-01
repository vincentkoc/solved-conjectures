import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! Automorphisms whose fixed field is precisely the scalar field
are the generators of the relative cyclic Galois group. -/
namespace Erdos722.CircleAgreementSets
open Finset IntermediateField

variable {A K : Type*} [Field A] [Field K] [Algebra A K]

theorem fixed_zpowers (σ : K ≃ₐ[A] K) (x : K) :
    x∈fixedField (Subgroup.zpowers σ) ↔ σ x=x := by
  rw [mem_fixedField_iff]
  constructor
  · exact fun h ↦ h _ (Subgroup.mem_zpowers σ)
  · intro hx τ ht
    obtain ⟨j,rfl⟩ := ht
    exact MulAction.mem_fixedBy_zpow (show x∈MulAction.fixedBy K σ from hx) j

variable [Finite K]

theorem exact_fixed_base (σ : K ≃ₐ[A] K) :
    (∀ x : K,σ x=x ↔ ∃ a : A,algebraMap A K a=x) ↔ Subgroup.zpowers σ=⊤ := by
  have eq : (∀ x : K,σ x=x ↔ ∃ a : A,algebraMap A K a=x) ↔
      fixedField (Subgroup.zpowers σ)=(⊥ : IntermediateField A K) := by
    constructor
    · intro h
      ext x
      exact (fixed_zpowers σ x).trans (h x)
    · intro h x
      rw [←fixed_zpowers,h]
      rfl
  rw [eq]
  constructor
  · intro h
    rw [←fixingSubgroup_fixedField (Subgroup.zpowers σ),h,fixingSubgroup_bot]
  · intro h
    rw [h,IsGalois.fixedField_top]

theorem generator_by_order {G : Type*} [Group G] [Finite G] (g : G) :
    Subgroup.zpowers g=⊤ ↔ orderOf g=Nat.card G := by
  refine ⟨orderOf_eq_card_of_zpowers_eq_top,fun h ↦ ?_⟩
  exact Subgroup.eq_top_of_card_eq _ ((Nat.card_zpowers g).trans h)

theorem exact_base_automorphisms :
    Nat.card {σ : K ≃ₐ[A] K // ∀ x : K,σ x=x ↔ ∃ a : A,algebraMap A K a=x}=
      Nat.totient (Module.finrank A K) := by
  classical
  let G := K ≃ₐ[A] K
  let := Fintype.ofFinite G
  let T := (univ : Finset G).filter (fun σ ↦ orderOf σ=Fintype.card G)
  have mem (σ : G) : (∀ x : K,σ x=x ↔ ∃ a : A,algebraMap A K a=x) ↔ σ∈T := by
    simp only [T,mem_filter,mem_univ,true_and,exact_fixed_base,generator_by_order,←Nat.card_eq_fintype_card]
    rfl
  rw [Nat.card_congr (Equiv.subtypeEquivRight mem),Nat.card_eq_fintype_card,Fintype.card_coe]
  have c : T.card=Nat.totient (Fintype.card G) := IsCyclic.card_orderOf_eq_totient (dvd_refl _)
  rw [c,←Nat.card_eq_fintype_card]
  exact congrArg Nat.totient (IsGalois.card_aut_eq_finrank A K)

end Erdos722.CircleAgreementSets

#print axioms Erdos722.CircleAgreementSets.fixed_zpowers
#print axioms Erdos722.CircleAgreementSets.exact_fixed_base
#print axioms Erdos722.CircleAgreementSets.generator_by_order
#print axioms Erdos722.CircleAgreementSets.exact_base_automorphisms
