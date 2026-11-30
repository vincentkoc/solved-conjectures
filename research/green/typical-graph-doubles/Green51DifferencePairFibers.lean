import Green51SparseFlatFamilies

/-! # Distinct pairs representing a single target sum -/

open scoped Pointwise

open Finset Green51SparseFlatMatchings
namespace Green51TypicalGraphDoubles
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [DecidableEq V]

theorem one_sum_separated (S U : Finset V) (z : V) :
    separated ((sum_edges S U).filter fun w => (∑ x ∈ w, x)=z) := by
  intro e he f hf ne
  obtain ⟨he,seq⟩ := mem_filter.mp he
  obtain ⟨hf,sfeq⟩ := mem_filter.mp hf
  by_contra nd
  obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp nd
  exact ne ((edge_at (edge_shape he).2.1 hv).trans
    ((congrArg (fun s => ({v,s-v}:Finset V)) (seq.trans sfeq.symm)).trans (edge_at (edge_shape hf).2.1 hv').symm))

theorem half_edge_budget [Fintype V] (S U : Finset V) (z : V) :
    ((sum_edges S U).filter fun w => (∑ x ∈ w, x)=z).card ≤ Fintype.card V/2 := by
  let E := (sum_edges S U).filter fun w => (∑ x ∈ w, x)=z
  have dis := one_sum_separated S U z
  have sz : (E.biUnion id).card=E.card*2 := by
    rw [card_biUnion (s:=E) (t:=id) (fun _ hx _ hy ne => dis _ hx _ hy ne)]
    calc
      _ = ∑ _ ∈ E, 2 := sum_congr rfl fun w hw => (edge_shape (mem_filter.mp hw).1).2.1
      _ = _ := by simp
  have inc := (E.biUnion id).card_le_univ
  change E.card ≤ Fintype.card V/2
  omega

theorem pair_partition [Fintype V] [Module (ZMod 2) V] {z : V} (ne : z≠0) :
    let E := sum_edges univ {z}
    separated E ∧ E.biUnion id = univ ∧ E.card*2=Fintype.card V := by
  classical
  let E := sum_edges univ {z}
  have dis : separated E := by
    intro e he f hf hne
    apply one_sum_separated univ {z} z e _ f _ hne
    · exact mem_filter.mpr ⟨he,mem_singleton.mp (edge_shape he).2.2⟩
    · exact mem_filter.mpr ⟨hf,mem_singleton.mp (edge_shape hf).2.2⟩
  have full : E.biUnion id=univ := by
    apply eq_univ_of_forall
    intro v
    have nz : v≠v+z := by simpa using ne
    have eq : v+(v+z)=z := by rw [←add_assoc,ZModModule.add_self,zero_add]
    have edge : ({v,v+z}:Finset V) ∈ E := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [nz]⟩,by simp [nz,eq]⟩
    exact mem_biUnion.mpr ⟨_,edge,by simp⟩
  refine ⟨dis,full,?_⟩
  change E.card*2 = Fintype.card V
  have cards := congrArg Finset.card full
  rw [card_biUnion (s:=E) (t:=id) (fun _ hx _ hy hn => dis _ hx _ hy hn),card_univ] at cards
  calc
    _ = ∑ _ ∈ E, 2 := by simp
    _ = ∑ w ∈ E, w.card := sum_congr rfl fun w hw => (edge_shape hw).2.1.symm
    _ = _ := cards

end Green51TypicalGraphDoubles

#print axioms Green51TypicalGraphDoubles.one_sum_separated
#print axioms Green51TypicalGraphDoubles.half_edge_budget
#print axioms Green51TypicalGraphDoubles.pair_partition
