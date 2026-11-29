import Green53AffineQuotientChannels

/-! # Counting pairs of quotients with a specified difference range -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking
namespace Green53MedianQuotientThreshold
open scoped Classical
local notation "F" => ZMod 2
variable {W : Type*} [Fintype W] [AddCommGroup W] [Module F W]

theorem range_class_size {l : ℕ} (f : Fin l→W) (H : Submodule F W) :
    (univ.filter fun g => (offset f g).range=H).card≤(Fintype.card H)^l := by
  classical
  let S := univ.filter fun g => (offset f g).range=H
  have diff (g : S) (j : Fin l) : g.val j-f j∈H := by
    rw [←(mem_filter.mp g.property).2]
    refine ⟨unit_word j,?_⟩
    simp [offset,combine_column]
  let v (g : S) (j : Fin l) : H := ⟨g.val j-f j,diff g j⟩
  have inj : Function.Injective v := by
    intro g u eqn
    apply Subtype.ext
    funext j
    have same := congrArg Subtype.val (congrFun eqn j)
    change g.val j-f j=u.val j-f j at same
    exact sub_left_inj.mp same
  have count := Fintype.card_le_of_injective v inj
  simpa only [Fintype.card_coe,Fintype.card_pi,prod_const,card_univ,Fintype.card_fin] using count

theorem proper_size (H : Submodule F W) (proper : H≠⊤) : Fintype.card H<Fintype.card W := by
  apply Fintype.card_lt_of_injective_not_surjective H.subtype Subtype.val_injective
  intro onto
  apply proper
  apply top_unique
  intro x _
  obtain ⟨z,hz⟩ := onto x
  exact hz ▸ z.property

theorem group_sum {l : ℕ} (f : Fin l→W) (w : Submodule F W→ℝ)
    (positive : ∀ H,0≤w H) :
    (∑ g : Fin l→W,w (offset f g).range) ≤
      ∑ H : Submodule F W,((Fintype.card H:ℝ)^l)*w H := by
  classical
  let h (g : Fin l→W) := (offset f g).range
  have identity : (∑ H : Submodule F W, ∑ g∈univ.filter (fun z => h z=H), w H)=
      ∑ g : Fin l→W,w (h g) := by
    rw [←sum_fiberwise_of_maps_to (g:=h) (s:=univ) (t:=univ) (fun _ _ => mem_univ _) (fun g => w (h g))]
    apply sum_congr rfl
    intro H _
    exact sum_congr rfl (fun g hg => congrArg w (mem_filter.mp hg).2.symm)
  rw [←identity]
  apply sum_le_sum
  intro H _
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (positive H)
  exact_mod_cast range_class_size f H

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.range_class_size
#print axioms Green53MedianQuotientThreshold.proper_size
#print axioms Green53MedianQuotientThreshold.group_sum
