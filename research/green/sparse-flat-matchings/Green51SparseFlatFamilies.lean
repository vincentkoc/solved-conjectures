import Green51WedgePacking
import Green51SidonForcedLabels

/-! # Counting edges and wedges with prescribed sums -/

open scoped Pointwise

open Finset
namespace Green51SparseFlatMatchings
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [DecidableEq V]

noncomputable def sum_edges (S U : Finset V) : Finset (Finset V) :=
  (S.powersetCard 2).filter fun e => (∑ x ∈ e, x) ∈ U

theorem edge_at {e : Finset V} (two : e.card = 2) {v : V} (hv : v ∈ e) :
    e = {v, (∑ x ∈ e, x) - v} := by
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp two
  have eq : ∑ x ∈ ({a,b} : Finset V), x = a+b := by simp [ne]
  rw [eq]
  rcases mem_insert.mp hv with rfl | hb
  · simp
  · obtain rfl := mem_singleton.mp hb
    simp [Finset.pair_comm]

theorem edge_shape {S U : Finset V} {e : Finset V} (he : e ∈ sum_edges S U) :
    e ⊆ S ∧ e.card = 2 ∧ (∑ x ∈ e, x) ∈ U := by
  obtain ⟨h,hs⟩ := mem_filter.mp he
  exact ⟨(mem_powersetCard.mp h).1,(mem_powersetCard.mp h).2,hs⟩

theorem edge_universe [Fintype V] (U : Finset V) :
    (sum_edges univ U).card ≤ Fintype.card V * U.card := by
  let all := (univ ×ˢ U).image fun p : V × V => ({p.1,p.2-p.1} : Finset V)
  have sub : sum_edges univ U ⊆ all := by
    intro e he
    obtain ⟨_,sz,sm⟩ := edge_shape he
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by omega)
    exact mem_image.mpr ⟨(v,_),mem_product.mpr ⟨mem_univ _,sm⟩,(edge_at sz hv).symm⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem wedge_universe [Fintype V] (U : Finset V) :
    (wedge_set (sum_edges univ U)).card ≤ Fintype.card V * U.card^2 := by
  let all := (univ ×ˢ (U ×ˢ U)).image fun p : V × (V × V) =>
    ({p.1,p.2.1-p.1} ∪ {p.1,p.2.2-p.1} : Finset V)
  have sub : wedge_set (sum_edges univ U) ⊆ all := by
    intro w hw
    obtain ⟨⟨e,f⟩,h,rfl⟩ := mem_image.mp hw
    obtain ⟨hp,_,nd⟩ := mem_filter.mp h
    obtain ⟨he,hf⟩ := mem_product.mp hp
    obtain ⟨_,se,te⟩ := edge_shape he
    obtain ⟨_,sf,tf⟩ := edge_shape hf
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp nd
    exact mem_image.mpr ⟨(v,_,_),mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨te,tf⟩⟩,
      congrArg₂ (· ∪ ·) (edge_at se hv).symm (edge_at sf hv').symm⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp [pow_two]))

theorem cover_edges [Module (ZMod 2) V] {S U : Finset V} (cover : U ⊆ S+S) :
    U.card ≤ (sum_edges S U).card+1 := by
  let E := sum_edges S U
  have incl : U ⊆ insert 0 (E.image fun e => ∑ x ∈ e, x) := by
    intro z hz
    by_cases zero : z=0
    · simp [zero]
    obtain ⟨a,ha,b,hb,ab⟩ := mem_add.mp (cover hz)
    have ne : a≠b := by
      intro h
      exact zero (by simpa [← ab,h,ZModModule.add_self])
    have sum : ∑ x ∈ ({a,b}:Finset V), x = z := by simpa [ne] using ab
    refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨{a,b},mem_filter.mpr ⟨?_,sum ▸ hz⟩,sum⟩))
    exact mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),by simp [ne]⟩
  exact (card_le_card incl).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1))

end Green51SparseFlatMatchings

#print axioms Green51SparseFlatMatchings.sum_edges
#print axioms Green51SparseFlatMatchings.edge_at
#print axioms Green51SparseFlatMatchings.edge_shape
#print axioms Green51SparseFlatMatchings.edge_universe
#print axioms Green51SparseFlatMatchings.wedge_universe
#print axioms Green51SparseFlatMatchings.cover_edges
