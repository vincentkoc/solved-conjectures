import Erdos722OddMatchingDimension
import Erdos722CyclicMatchProbability

/-! A translated image of a block specifies a matching of its points with the second block. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv CyclicPacking
open scoped Classical
noncomputable section

theorem translate_match_iff_witness {X : Type*} [DecidableEq X] {A B : Finset X} {τ g : Perm X} :
    translateMatch A B τ g ↔ ∃ e : ↥A ≃ ↥B,∀ x : ↥A,g (e x).val=τ (g x.val) := by
  classical
  constructor
  · intro hit
    let ρ := (g.trans τ).trans g.symm
    have iff_mem (x : X) : x∈A ↔ ρ x∈B := by
      have eq := congrArg (fun S : Finset X => τ (g x)∈S) hit
      simpa only [mem_map_equiv,symm_apply_apply,ρ,trans_apply] using Iff.of_eq eq
    refine ⟨ρ.subtypeEquiv iff_mem,?_⟩
    intro x
    simp [ρ]
  · rintro ⟨e,hit⟩
    apply Finset.ext
    intro z
    constructor
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      exact mem_map.mpr ⟨(e ⟨x,hx⟩).val,(e ⟨x,hx⟩).property,hit ⟨x,hx⟩⟩
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
      let x := e.symm ⟨y,hy⟩
      refine mem_map.mpr ⟨g x.val,mem_map.mpr ⟨x.val,x.property,rfl⟩,?_⟩
      change τ (g x.val)=g y
      simpa only [x,apply_symm_apply] using (hit x).symm

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem conditional_translate_count {U A B : Finset G} (same : A.card=B.card)
    (V : Finset (Perm G)) (agree : ∀ g∈V,∀ h∈V,∀ x∈U,g x=h x)
    (hit : ∀ g∈V,∃ a : G,translateMatch A B (Equiv.mulRight a) g) :
    V.card≤A.card.factorial*((Fintype.card G)^(matchingDimension A.card (A∩U).card (B∩U).card)*
      (Fintype.card G-(U∪A∪B).card).factorial) := by
  classical
  let family (e : ↥A ≃ ↥B) := V.filter fun g => ∃ a : G,∀ x : ↥A,g (e x).val=g x.val*a
  have cover : V⊆univ.biUnion family := by
    intro g hg
    obtain ⟨a,h⟩ := hit g hg
    obtain ⟨e,he⟩ := translate_match_iff_witness.mp h
    exact mem_biUnion.mpr ⟨e,mem_univ _,mem_filter.mpr ⟨hg,a,he⟩⟩
  have each (e : ↥A ≃ ↥B) := matching_dimension_bound e (family e)
    (fun g hg h hh => agree g (mem_filter.mp hg).1 h (mem_filter.mp hh).1)
    (fun _ h => (mem_filter.mp h).2)
  let eqv : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using same)
  exact ((card_le_card cover).trans card_biUnion_le).trans
    ((sum_le_sum (fun e _ => each e)).trans_eq (by simp [Fintype.card_equiv eqv]))

#print axioms translate_match_iff_witness
#print axioms conditional_translate_count
end
end Erdos722.OddRegularPoisson
