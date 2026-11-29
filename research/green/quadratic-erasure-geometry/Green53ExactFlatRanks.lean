import Green53InjectiveFlatGeometry

/-! # The largest linear and affine flat in the surviving common differences -/

open scoped Pointwise

open AffineSubspace
namespace Green53ErasedGeometry

local notation "F" => ZMod 2
variable {U V I : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

structure FlatRanks (A : Set U) (l a : ℕ) : Prop where
  linear_bound : ∀ H : Submodule F U,(H : Set U)⊆A → Module.finrank F H≤l
  linear_witness : ∃ H : Submodule F U,(H : Set U)⊆A ∧ Module.finrank F H=l
  affine_bound : ∀ S : AffineSubspace F U,(S : Set U).Nonempty → (S : Set U)⊆A → Module.finrank F S.direction≤a
  affine_witness : ∃ S : AffineSubspace F U,(S : Set U).Nonempty ∧ (S : Set U)⊆A ∧ Module.finrank F S.direction=a

theorem cone_ranks [Fintype I] [Fintype V] [Nontrivial V] :
    FlatRanks (column_cone I V) (Module.finrank F V) (max (Module.finrank F V) (Fintype.card I)) := by
  obtain ⟨H,hH,dim⟩ := zero_column_flat (I:=I) (V:=V)
  refine ⟨linear_cone_bound,⟨H,hH,dim⟩,affine_cone_bound,?_⟩
  by_cases large : Fintype.card I≤Module.finrank F V
  · rw [max_eq_left large]
    refine ⟨H.toAffineSubspace,⟨0,H.zero_mem⟩,hH,?_⟩
    exact (congrArg (fun K : Submodule F (V × (I→V)) => Module.finrank F K)
      (Submodule.toAffineSubspace_direction H)).trans dim
  · rw [max_eq_right (Nat.le_of_not_ge large)]
    obtain ⟨v,hv⟩ := exists_ne (0:V)
    exact fixed_column_flat v hv

theorem image_ranks [Finite U] [Finite V] (L : U →ₗ[F] V) (inj : Function.Injective L)
    {l a : ℕ} {A : Set U} (r : FlatRanks A l a) : FlatRanks (L '' A) l a := by
  refine ⟨?_,?_,?_,?_⟩
  · intro H h
    obtain ⟨K,hK,eq'⟩ := pulled_linear L inj A H h
    exact eq' ▸ r.linear_bound K hK
  · obtain ⟨H,h,eq'⟩ := r.linear_witness
    exact ⟨H.map L,fun _ ⟨v,hv,e⟩ => ⟨v,h hv,e⟩,(image_rank L inj H).trans eq'⟩
  · intro S hit h
    obtain ⟨T,ht,hT,eq'⟩ := pulled_affine L inj A S hit h
    exact eq' ▸ r.affine_bound T ht hT
  · obtain ⟨S,⟨x,hx⟩,inside,eq'⟩ := r.affine_witness
    refine ⟨S.map L.toAffineMap,⟨L x,mem_map_of_mem _ hx⟩,?_,?_⟩
    · rintro _ ⟨v,hv,e⟩
      exact ⟨v,inside hv,e⟩
    · rw [map_direction]
      exact (image_rank L inj S.direction).trans eq'

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.FlatRanks
#print axioms Green53ErasedGeometry.cone_ranks
#print axioms Green53ErasedGeometry.image_ranks
