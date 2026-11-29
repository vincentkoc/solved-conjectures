import Green51SuccessiveCellConditioning

/-! # Sequential exposure of disjoint cells of one uniformly permuted partition -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51BalancedOmissions
variable {X ι : Type*} [Fintype X] [DecidableEq X] [DecidableEq ι]

noncomputable def unexposed (C : ι → Finset X) (I : Finset ι) : Finset X :=
  univ \ I.biUnion C

def observed (C : ι → Finset X) (P : ι → Finset X → Prop) (I : Finset ι) (g : Equiv.Perm X) : Prop :=
  ∀ i∈I,P i ((C i).map g.toEmbedding)

theorem map_composite (B : Finset X) (g h : Equiv.Perm X) :
    B.map (g*h).toEmbedding=(B.map h.toEmbedding).map g.toEmbedding := by
  rw [map_map]
  rfl

theorem observed_invariant (C : ι → Finset X) (P : ι → Finset X → Prop)
    (I : Finset ι) (g : Equiv.Perm X) (h : Equiv.Perm (unexposed C I)) :
    observed C P I (g*residual_shuffle (unexposed C I) h) ↔ observed C P I g := by
  have same (i : ι) (hi : i∈I) :
      (C i).map (g*residual_shuffle (unexposed C I) h).toEmbedding=(C i).map g.toEmbedding := by
    rw [map_composite,shuffle_fixed]
    apply disjoint_left.mpr
    intro x hx hr
    exact (mem_sdiff.mp hr).2 (mem_biUnion.mpr ⟨i,hi,hx⟩)
  unfold observed
  exact forall_congr' (fun i => forall_congr' (fun hi => by rw [same i hi]))

theorem unused_contains (C : ι → Finset X) {I : Finset ι} {i : ι}
    (sep : ∀ j∈I,Disjoint (C i) (C j)) : C i⊆unexposed C I := by
  intro x hx
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro inU
  obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp inU
  exact disjoint_left.mp (sep j hj) hx hxj

theorem count_used (C : ι → Finset X) (I : Finset ι) :
    Fintype.card X-(unexposed C I).card ≤ ∑ i∈I,(C i).card := by
  classical
  have sub := card_le_univ (I.biUnion C)
  simp only [unexposed,card_sdiff_of_subset (subset_univ _),card_univ,Nat.sub_sub_self sub]
  exact card_biUnion_le

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.unexposed
#print axioms Green51BalancedOmissions.observed
#print axioms Green51BalancedOmissions.map_composite
#print axioms Green51BalancedOmissions.observed_invariant
#print axioms Green51BalancedOmissions.unused_contains
#print axioms Green51BalancedOmissions.count_used
