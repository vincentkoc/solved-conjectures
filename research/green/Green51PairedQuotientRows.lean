import Green51FaithfulSumLifts

/-! # A full image from the two rows of a binary linear projection -/

open Finset Module
open scoped Classical Pointwise

namespace Green51QuotientLifts
local notation "F" => ZMod 2
variable {V Z : Type*} [AddCommGroup V] [Module F V] [DecidableEq V]
  [AddCommGroup Z] [Module F Z] [DecidableEq Z] [Fintype Z]

/-- A family that maps onto a bit and a vector admits a lift by one vector.
The mixed sums between the two bit rows cover two full vector coordinates. -/
theorem paired_rows (S : Finset V) (Q : V →ₗ[F] F×Z)
    (onto : S.image Q=univ)
    (cap : ∀ (W : Submodule F V) (x : V), x +ᵥ (W:Set V) ⊆ ↑(S+S) → finrank F W≤2) :
    ∃ (C : Finset (V×Z)) (P : (V×Z) →ₗ[F] Z×Z), C.card=S.card ∧
      (C+C).image P=univ ∧ ∀ (W : Submodule F (V×Z)) (x : V×Z),
        x +ᵥ (W:Set (V×Z)) ⊆ ↑(C+C) → finrank F W≤2 := by
  let f (s : V) : V×Z := (s,if (Q s).1=0 then 0 else (Q s).2)
  let C := S.image f
  let T : (V×Z) →ₗ[F] Z := (LinearMap.snd F F Z).comp (Q.comp (LinearMap.fst F V Z))
  let J := LinearMap.snd F V Z
  let P := (T-J).prod J
  have inj : Function.Injective f := fun _ _ e => congrArg Prod.fst e
  have count : C.card=S.card := card_image_of_injective _ inj
  have first : C.image (LinearMap.fst F V Z) = S := by simp [C,f,image_image,Function.comp_def]
  have row (b : F) (z : Z) : ∃ s ∈ S, Q s=(b,z) := by
    have hit : (b,z) ∈ S.image Q := onto ▸ mem_univ _
    exact mem_image.mp hit
  have eval (x : V) (z : Z) : P (x,z) = ((Q x).2-z,z) := rfl
  have full : (C+C).image P=univ := eq_univ_of_forall (fun y => by
    obtain ⟨a,ha,ea⟩ := row 0 y.1
    obtain ⟨b,hb,eb⟩ := row 1 y.2
    have h1 : f a ∈ C := mem_image_of_mem _ ha
    have h2 : f b ∈ C := mem_image_of_mem _ hb
    apply mem_image.mpr
    refine ⟨f a+f b,add_mem_add h1 h2,?_⟩
    rw [map_add]
    simp only [f,ea,eb,ite_true,one_ne_zero,ite_false,eval,sub_zero,sub_self]
    exact Prod.ext (add_zero _) (zero_add _))
  refine ⟨C,P,count,full,lifts_avoid C (LinearMap.fst F V Z)
    ((congrArg Finset.card first).trans count.symm) ?_⟩
  rwa [first]

end Green51QuotientLifts

#print axioms Green51QuotientLifts.paired_rows
