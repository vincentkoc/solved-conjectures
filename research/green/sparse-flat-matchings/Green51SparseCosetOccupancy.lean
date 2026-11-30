import Green51SparseFlatFamilies
import Green51SparseMatchingCount

/-! # Sampling bounds for crowded translates -/

open scoped Pointwise

open Finset
namespace Green51SparseFlatMatchings
open scoped Classical
variable {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y] [DecidableEq V]

theorem scaled_union_le {ι α : Type*} [DecidableEq α] (I : Finset ι) (B : ι → Finset α) (s a : ℕ)
    (bound : ∀ i ∈ I, (B i).card * s ≤ a) : (I.biUnion B).card * s ≤ I.card*a := calc
  _ ≤ (∑ i ∈ I, (B i).card) * s := Nat.mul_le_mul_right _ card_biUnion_le
  _ = ∑ i ∈ I, (B i).card * s := sum_mul ..
  _ ≤ ∑ _ ∈ I, a := sum_le_sum bound
  _ = _ := by simp

noncomputable def many_in (e : V ≃ X × Y) (T : Finset V) (j : ℕ) :=
  (T.powersetCard j).biUnion (containing e)

theorem many_in_count (e : V ≃ X × Y) (T : Finset V) (j : ℕ) :
    (many_in e T j).card * Fintype.card Y ^ j ≤ T.card.choose j * Fintype.card Y ^ Fintype.card X := by
  rw [← card_powersetCard j T]
  apply scaled_union_le
  intro w hw
  rw [← (mem_powersetCard.mp hw).2]
  exact forced_bound e w

theorem many_in_mem {e : V ≃ X × Y} {T : Finset V} {f : X → Y} {j : ℕ}
    (big : j ≤ (T ∩ sample e f).card) : f ∈ many_in e T j := by
  obtain ⟨P,sub,sz⟩ := exists_subset_card_eq big
  exact mem_biUnion.mpr ⟨P,mem_powersetCard.mpr ⟨sub.trans inter_subset_left,sz⟩,
    mem_filter.mpr ⟨mem_univ _,sub.trans inter_subset_right⟩⟩

theorem incident_bound [AddCommGroup V] (S U : Finset V) (v : V) :
    ((sum_edges S U).filter (v ∈ ·)).card ≤ ((U.image (· - v)) ∩ S).card := by
  classical
  let E := (sum_edges S U).filter (v ∈ ·)
  let peer := fun e : Finset V => (∑ x ∈ e, x) - v
  have form {e} (he : e ∈ E) : e = {v,peer e} :=
    edge_at (edge_shape (mem_filter.mp he).1).2.1 (mem_filter.mp he).2
  have inj : Set.InjOn peer E := by
    intro a ha b hb eq
    exact (form ha).trans ((congrArg (fun z => ({v,z}:Finset V)) eq).trans (form hb).symm)
  have sub : E.image peer ⊆ (U.image (· - v)) ∩ S := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    have d := edge_shape (mem_filter.mp he).1
    refine mem_inter.mpr ⟨mem_image.mpr ⟨_,d.2.2,rfl⟩,d.1 ?_⟩
    exact (congrArg (fun u : Finset V => peer e ∈ u) (form he)).mpr (by simp)
  exact (card_image_of_injOn inj).symm.le.trans (card_le_card sub)

end Green51SparseFlatMatchings

#print axioms Green51SparseFlatMatchings.scaled_union_le
#print axioms Green51SparseFlatMatchings.many_in
#print axioms Green51SparseFlatMatchings.many_in_count
#print axioms Green51SparseFlatMatchings.many_in_mem
#print axioms Green51SparseFlatMatchings.incident_bound
