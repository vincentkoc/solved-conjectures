import Erdos722CyclicMatchingCounts
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact completion counts and averaging for pointwise constraints on finite relabellings. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def pinnedFibre (U : Finset X) (g : Perm X) : Finset (Perm X) :=
  univ.filter fun h => ∀ x∈U,h x=g x

theorem pinned_fibre_card (U : Finset X) (g : Perm X) :
    (pinnedFibre U g).card=(Fintype.card X-U.card).factorial := by
  classical
  apply le_antisymm
  · exact CyclicPacking.completion_bound U _ fun h hh j hj x hx =>
      ((mem_filter.mp hh).2 x hx).trans ((mem_filter.mp hj).2 x hx).symm
  · let enc (u : Perm ↥(Uᶜ)) : ↥(pinnedFibre U g) := ⟨g*Perm.ofSubtype u,by
          apply mem_filter.mpr
          refine ⟨mem_univ _,?_⟩
          intro x hx
          change g (Perm.ofSubtype u x)=g x
          rw [Perm.ofSubtype_apply_of_not_mem u (by simpa using hx : x∉Uᶜ)]⟩
    have inj : Function.Injective enc := by
      intro u v h
      have eq : g*Perm.ofSubtype u=g*Perm.ofSubtype v := congrArg Subtype.val h
      exact Perm.ofSubtype_injective (mul_left_cancel eq)
    simpa only [Fintype.card_perm,Fintype.card_coe,card_compl] using Fintype.card_le_of_injective enc inj

/-- A uniform bound on each full pointwise fibre also holds after conditioning on any event
determined by the images of those points. -/
theorem sum_over_pinned_fibres (U : Finset X) (V : Finset (Perm X)) (f : Perm X → ℕ)
    (A B : ℕ) (stable : ∀ g∈V,∀ h∈pinnedFibre U g,h∈V)
    (bound : ∀ g∈V,A*(∑ h∈pinnedFibre U g,f h)≤B*(pinnedFibre U g).card) :
    A*(∑ g∈V,f g)≤B*V.card := by
  classical
  let key (g : Perm X) : U → X := fun x => g x.val
  let K := V.image key
  have cover : ∀ g∈V,key g∈K := fun g hg => mem_image_of_mem key hg
  have fibre (g : Perm X) (hg : g∈V) : V.filter (fun h => key h=key g)=pinnedFibre U g := by
    ext h
    constructor
    · intro hh
      exact mem_filter.mpr ⟨mem_univ _,fun x hx => congrFun (mem_filter.mp hh).2 ⟨x,hx⟩⟩
    · intro hh
      exact mem_filter.mpr ⟨stable g hg h hh,funext fun x => (mem_filter.mp hh).2 x.val x.property⟩
  calc
    _ = ∑ k∈K,A*(∑ g∈V.filter (fun h => key h=k),f g) := by rw [←mul_sum,sum_fiberwise_of_maps_to cover]
    _ ≤ ∑ k∈K,B*(V.filter (fun h => key h=k)).card := by
      apply sum_le_sum
      intro k hk
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hk
      rw [fibre g hg]
      exact bound g hg
    _ = _ := by rw [←mul_sum,←card_eq_sum_card_fiberwise cover]

#print axioms pinnedFibre
#print axioms pinned_fibre_card
#print axioms sum_over_pinned_fibres
end
end Erdos722.OddRegularPoisson
