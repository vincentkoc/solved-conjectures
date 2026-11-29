import Erdos722RefinementExponentialFamilies

/-! # Universal bounds on supported families at and below the sharp threshold -/
namespace Erdos722.BlockRefinements.Model
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

private theorem representatives (F : Finset (Finset (Finset V)))
    (h : ∀ H∈F,∃ w : M.Word,M.blocks w=H) :
    ∃ W : Finset M.Word,W.card=F.card ∧ (∀ w∈W,M.blocks w∈F) ∧ Set.InjOn M.blocks W := by
  classical
  choose f hf using fun i : F => h i.val i.property
  have inj : Function.Injective f := by
    intro i j e
    exact Subtype.ext ((hf i).symm.trans ((congrArg M.blocks e).trans (hf j)))
  refine ⟨univ.image f,by simp [card_image_of_injective _ inj],?_,?_⟩
  · rintro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    rw [hf];exact i.property
  · intro u hu w hw eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    exact congrArg f (Subtype.ext ((hf i).symm.trans (eq.trans (hf j))))

/-- The converse needs only the identity relabelling and allows equality in the pairwise cap. -/
theorem subcritical_family (F : Finset (Finset (Finset V))) (km : k≤m) (master : 0<M.master.card)
    {θ : ℝ} (lt : θ<threshold t k m) (one : θ≤1)
    (support : ∀ H∈F,∃ w : M.Word,M.blocks w=H)
    (cap : ∀ H∈F,∀ K∈F,H≠K → ((H∩K).card:ℝ)≤θ*((M.master.card:ℝ)*M.pattern.card)) :
    (F.card:ℝ)≤(1-θ)/(threshold t k m-θ) := by
  obtain ⟨W,size,inside,inj⟩ := M.representatives F support
  have bound := M.below_critical W km master (M.pattern_positive km) (M.fraction_eq km ▸ lt) one
    (fun a ha b hb ne => cap _ (inside _ ha) _ (inside _ hb) (fun e => ne (inj ha hb e)))
  simpa only [size,M.fraction_eq km] using bound

theorem critical_family (F : Finset (Finset (Finset V))) (km : k≤m) (master : 0<M.master.card)
    (proper : M.pattern.card<m.choose k) (support : ∀ H∈F,∃ w : M.Word,M.blocks w=H)
    (cap : ∀ H∈F,∀ K∈F,H≠K → ((H∩K).card:ℝ)≤threshold t k m*((M.master.card:ℝ)*M.pattern.card)) :
    (F.card:ℝ)*(1-threshold t k m)≤(M.master.card:ℝ)*m.choose k-1 := by
  obtain ⟨W,size,inside,inj⟩ := M.representatives F support
  have bound := M.at_critical W km master (M.pattern_positive km) proper
    (fun a ha b hb ne => M.fraction_eq km ▸ cap _ (inside _ ha) _ (inside _ hb) (fun e => ne (inj ha hb e)))
  simpa only [size,M.fraction_eq km,M.pool_card,Nat.cast_mul] using bound

#print axioms critical_family
#print axioms subcritical_family
end
end Erdos722.BlockRefinements.Model
