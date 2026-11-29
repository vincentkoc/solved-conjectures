import Green51DirectionNullity

/-! # Projection along a missing binary secant -/

namespace Green51SecantProjection
open Finset Green53ParityThreshold Green51Nullity
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

theorem secant {D : Finset G} (nz : 0 ∉ D) {a b : G} (ha : a ∈ D) (hb : b ∈ D)
    (ne : a ≠ b) (miss : a+b ∉ D) :
    ∃ f : G →ₗ[F] G, 0 ∉ D.image f ∧ (D.image f).card < D.card ∧
      (D.image f).card + rank D ≤ D.card + rank (D.image f) := by
  classical
  let x := a+b
  have xn : x ≠ 0 := fun h => ne (add_right_cancel (h.trans (ZModModule.add_self b).symm))
  obtain ⟨l,one⟩ := Module.Projective.exists_dual_eq_one F xn
  let f : G →ₗ[F] G := LinearMap.id + l.smulRight x
  have eval (v : G) : f v = v + l v • x := rfl
  have fx : f x=0 := by rw [eval,one,one_smul,ZModModule.add_self]
  have same : f a=f b := by
    rw [show x=a+b from rfl,map_add] at fx
    exact add_right_cancel (fx.trans (ZModModule.add_self (f b)).symm)
  have few : (D.image f).card < D.card := lt_of_le_of_ne card_image_le (fun eq =>
    ne ((card_image_iff.mp eq) ha hb same))
  let U := Submodule.span F ((D.image f : Finset G):Set G)
  let X := Submodule.span F ({x}:Set G)
  have reconstruct (v : G) : v=f v + l v • x := by rw [eval,add_assoc,ZModModule.add_self,add_zero]
  have inc : Submodule.span F (D:Set G) ≤ U ⊔ X := by
    apply Submodule.span_le.mpr
    intro v hv
    rw [reconstruct v]
    exact Submodule.add_mem_sup (Submodule.subset_span (mem_image_of_mem f hv))
      (X.smul_mem _ (Submodule.mem_span_singleton_self x))
  have dims := (Submodule.finrank_mono inc).trans (Submodule.finrank_add_le_finrank_add_finrank U X)
  have dx : Module.finrank F X=1 := finrank_span_singleton xn
  change rank D ≤ rank (D.image f) + Module.finrank F X at dims
  refine ⟨f,?_,few,by omega⟩
  intro hz
  obtain ⟨v,hv,zero⟩ := mem_image.mp hz
  have h := reconstruct v
  rw [zero,zero_add] at h
  rcases (show ∀ t:F,t=0 ∨ t=1 by decide) (l v) with t|t
  · rw [t,zero_smul] at h
    exact nz (h ▸ hv)
  · rw [t,one_smul] at h
    exact miss (show x∈D from h ▸ hv)
end Green51SecantProjection

#print axioms Green51SecantProjection.secant
