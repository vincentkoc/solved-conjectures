import Erdos722PinnedPermutationCounts
import Erdos722RegularPairTargets

/-! On the permutations with prescribed pointwise values, the remaining
permutation is exactly uniform on the complement of the prescribed points. -/

namespace Erdos722.DenseRegularCollisions
open Finset Equiv OddRegularPoisson
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def extendOnComplement (U : Finset X) (g : Perm X) : Perm ↥(Uᶜ) ↪ Perm X where
  toFun u := g * Perm.ofSubtype u
  inj' := fun _ _ h => Perm.ofSubtype_injective (mul_left_cancel h)

theorem complement_parametrization (U : Finset X) (g : Perm X) :
    (univ : Finset (Perm ↥(Uᶜ))).map (extendOnComplement U g) = pinnedFibre U g := by
  have incl : (univ : Finset (Perm ↥(Uᶜ))).map (extendOnComplement U g) ⊆ pinnedFibre U g := by
    intro p hp
    obtain ⟨u, _, rfl⟩ := mem_map.mp hp
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro x hx
    change g (Perm.ofSubtype u x) = g x
    rw [Perm.ofSubtype_apply_of_not_mem u (by simpa using hx : x∉Uᶜ)]
  apply eq_of_subset_of_card_le incl
  rw [pinned_fibre_card, card_map, card_univ, Fintype.card_perm, Fintype.card_coe, card_compl]

def liftComplementSet (U : Finset X) (g : Perm X) : Finset ↥(Uᶜ) ↪ Finset X :=
  let inc : ↥(Uᶜ) ↪ X := Function.Embedding.subtype _
  let f := inc.trans g.toEmbedding
  ⟨fun S => S.map f, Finset.map_injective f⟩

def cutComplement (U A : Finset X) : Finset ↥(Uᶜ) := A.subtype (· ∈ Uᶜ)

theorem complement_cut_restores (U A : Finset X) (outside : A⊆Uᶜ) :
    (cutComplement U A).map (Function.Embedding.subtype (·∈Uᶜ)) = A :=
  subtype_map_of_mem fun _ hx => outside hx

theorem complement_transport (U A : Finset X) (outside : A⊆Uᶜ) (g : Perm X) (u : Perm ↥(Uᶜ)) :
    A.map (extendOnComplement U g u).toEmbedding =
      liftComplementSet U g ((cutComplement U A).map u.toEmbedding) := by
  let inc : ↥(Uᶜ) ↪ X := Function.Embedding.subtype _
  calc
    _ = ((cutComplement U A).map inc).map (extendOnComplement U g u).toEmbedding := by
      rw [show (cutComplement U A).map inc = A from complement_cut_restores U A outside]
    _ = _ := by
      change ((cutComplement U A).map inc).map _ = ((cutComplement U A).map u.toEmbedding).map _
      rw [map_map, map_map]
      congr 1
      ext x
      change g (Perm.ofSubtype u x.val) = g (u x).val
      rw [Perm.ofSubtype_apply_of_mem u x.property]

#print axioms extendOnComplement
#print axioms complement_parametrization
#print axioms liftComplementSet
#print axioms cutComplement
#print axioms complement_cut_restores
#print axioms complement_transport
end
end Erdos722.DenseRegularCollisions
