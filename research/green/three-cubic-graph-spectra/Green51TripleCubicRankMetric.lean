import Green51IndependentCubicPatternCounts

/-! # rank distance of three binary-linear maps -/

open scoped Pointwise

open Green51FibreBalance

namespace Green51TripleCubicSpectra

variable {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]

noncomputable def rankOf (f : V →ₗ[F] W) : ℕ := Module.finrank F (LinearMap.range f)

theorem rank_add_le (f g : V →ₗ[F] W) : rankOf (f+g) ≤ rankOf f+rankOf g := by
  exact (Submodule.finrank_mono (LinearMap.range_add_le f g)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_triangle (f g : V →ₗ[F] W) :
    rankOf f ≤ rankOf g+rankOf (f+g) ∧ rankOf g ≤ rankOf f+rankOf (f+g) ∧
    rankOf (f+g) ≤ rankOf f+rankOf g := by
  have twice (v : W) : v+v=0 := by
    rw [←two_smul F v,show (2:F)=0 by decide,zero_smul]
  have ff : f+f=0 := LinearMap.ext (fun x => twice (f x))
  have gg : g+g=0 := LinearMap.ext (fun x => twice (g x))
  refine ⟨?_,?_,rank_add_le f g⟩
  · simpa only [add_left_comm g f g,gg,add_zero] using rank_add_le g (f+g)
  · simpa only [←add_assoc,ff,zero_add] using rank_add_le f (f+g)

theorem rank_prod {X Y : Type*} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    (f : V →ₗ[F] W) (g : X →ₗ[F] Y) : rankOf (f.prodMap g)=rankOf f+rankOf g := by
  rw [rankOf, LinearMap.range_prodMap]
  let e : (f.range.prod g.range) ≃ₗ[F] (f.range × g.range) :=
    { toFun := fun x => (⟨x.1.1,x.2.1⟩,⟨x.1.2,x.2.2⟩)
      invFun := fun x => ⟨(x.1,x.2),x.1.2,x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.trans Module.finrank_prod

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.rank_add_le
#print axioms Green51TripleCubicSpectra.rank_triangle
#print axioms Green51TripleCubicSpectra.rank_prod
