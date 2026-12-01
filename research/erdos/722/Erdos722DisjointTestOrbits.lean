import Erdos722EquivariantTestAveraging

/-! Pack translated certificates. Every subset meeting every translate meets
the resulting family at least once per packed copy. -/
namespace Erdos722.CircleTestDistance
open Finset
open scoped Classical
variable {α G : Type*} [DecidableEq α] [Group G] [Fintype G]
variable (D : Finset α) (act : G → α → α)

theorem avoids_small_set (balance : ∀ x∈D,∀ y∈D,D.card*fiberSize act x y=Fintype.card G)
    {A B : Finset α} (ha : A⊆D) (hb : B⊆D) (small : A.card*B.card<D.card) :
    ∃ g : G,Disjoint (A.image (act g)) B := by
  classical
  by_contra! none
  apply (Nat.not_le_of_lt small)
  apply hit_orbit D act balance ha hb
  intro g
  obtain ⟨z,hz,hB⟩ := not_disjoint_iff.mp (none g)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hB⟩⟩

theorem pack_tests (balance : ∀ x∈D,∀ y∈D,D.card*fiberSize act x y=Fintype.card G)
    (stable : ∀ g x,x∈D → act g x∈D) (inj : ∀ g,Function.Injective (act g))
    {A : Finset α} (ha : A⊆D) (n : ℕ) (room : ∀ j<n,j*A.card^2<D.card) :
    ∃ T⊆D,T.card=n*A.card ∧ ∀ B : Finset α,(∀ g : G,¬Disjoint (A.image (act g)) B) → n≤(T∩B).card := by
  classical
  induction n with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨T,ht,size,meets⟩ := ih (fun j hj ↦ room j (by omega))
    have small : A.card*T.card<D.card := by rw [size];convert room n (by omega) using 1;ring
    obtain ⟨g,dis⟩ := avoids_small_set D act balance ha ht small
    let U := A.image (act g)
    have dis' : Disjoint U T := dis
    have sub : U⊆D := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact stable g x (ha hx)
    refine ⟨U∪T,union_subset sub ht,?_,?_⟩
    · rw [card_union_of_disjoint dis',size,show U.card=A.card from card_image_of_injective _ (inj g),Nat.succ_mul,add_comm]
    intro B hit
    have old := meets B hit
    have add : 0<(U∩B).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (hit g))
    have sep : Disjoint (U∩B) (T∩B) := dis'.mono inter_subset_left inter_subset_left
    rw [union_inter_distrib_right,card_union_of_disjoint sep]
    omega

end Erdos722.CircleTestDistance

#print axioms Erdos722.CircleTestDistance.avoids_small_set
#print axioms Erdos722.CircleTestDistance.pack_tests
