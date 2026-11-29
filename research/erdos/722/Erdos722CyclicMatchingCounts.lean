import Erdos722CyclicLabelPropagation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Count label permutations subject to a prescribed matching of two free
sets. The heads determine the union, and its complement can be permuted. -/
namespace Erdos722.CyclicPacking
open Finset Equiv
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem completion_bound (C : Finset X) (V : Finset (Perm X))
    (same : ∀ g∈V,∀ h∈V,∀ x∈C,g x=h x) :
    V.card≤(Fintype.card X-C.card).factorial := by
  classical
  obtain eq|⟨g₀,h₀⟩ := V.eq_empty_or_nonempty
  · simp [eq]
  let T := (C.map g₀.toEmbedding)ᶜ
  have image_eq (g : V) : C.map g.val.toEmbedding=C.map g₀.toEmbedding := by
    rw [map_eq_image,map_eq_image]
    exact image_congr (same _ g.property _ h₀)
  have comp (g : V) (x : X) : x∈Cᶜ ↔ g.val x∈T := by
    change x∈Cᶜ ↔ g.val x∈(C.map g₀.toEmbedding)ᶜ
    rw [←image_eq g,mem_compl,mem_compl]
    apply not_congr
    constructor
    · exact fun hx => mem_map.mpr ⟨x,hx,rfl⟩
    · rintro m
      obtain ⟨y,hy,e⟩ := mem_map.mp m
      exact g.val.injective e ▸ hy
  let enc (g : V) : ↥(Cᶜ) ≃ T := g.val.subtypeEquiv (comp g)
  have inj : Function.Injective enc := by
    intro g h eq
    apply Subtype.ext
    ext x
    by_cases hx : x∈C
    · exact same _ g.property _ h.property x hx
    · exact congrArg Subtype.val (DFunLike.congr_fun eq (⟨x,mem_compl.mpr hx⟩ : ↥(Cᶜ)))
  have count := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_equiv (enc ⟨g₀,h₀⟩),Fintype.card_coe,Fintype.card_coe,card_compl] at count
  exact count

theorem fixed_matching_bound (A B : Finset X) (f : X → X) (onto : A.image f=B)
    (τ : Perm X) (long : LongCycles τ (A∩B).card) (V : Finset (Perm X))
    (intertwines : ∀ g∈V,∀ x∈A,g (f x)=τ (g x)) :
    V.card≤(Fintype.card X)^(A\B).card*(Fintype.card X-(A∪B).card).factorial := by
  classical
  let key (g : Perm X) : ↥(A\B) → X := fun x => g x
  have cover : ∀ g∈V,key g∈(univ : Finset (↥(A\B) → X)) := fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise cover]
  apply (sum_le_sum ?_).trans_eq
    (show (∑ _v : ↥(A\B) → X,(Fintype.card X-(A∪B).card).factorial)=_ by
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_coe]
      rfl)
  intro v _
  apply completion_bound
  intro g hg h hh
  obtain ⟨gm,gk⟩ := mem_filter.mp hg
  obtain ⟨hm,hk⟩ := mem_filter.mp hh
  apply determined_on_union A B f onto τ long _ _ (intertwines _ gm) (intertwines _ hm)
  intro x hx
  exact congrFun (gk.trans hk.symm) (⟨x,hx⟩ : ↥(A\B))

#print axioms completion_bound
#print axioms fixed_matching_bound
end
end Erdos722.CyclicPacking
