import Erdos722CriticalCycleLabellings
import Erdos722MaximalPackingExtension
import Erdos722HigherRankPrescribedGroups

/-! Prescribed critical designs admit a complete packing by right translates
for any finite group of the given order. Dense partial inputs exist at every
large order by maximal extension. -/
namespace Erdos722.CriticalOrbitPacking
open Finset Equiv Filter BlockRefinements RegularPacking HigherRegularPacking CyclicPacking
open scoped Classical
noncomputable section
variable {X G : Type*} [Group G] [Fintype G]

private theorem group_of_clear (D : Finset (Finset X)) (w : X≃G) (non : D.Nonempty)
    (avoid : ∀ S : Finset (Perm G),(∀ s∈S,∀ x,s x≠x) → S.card≤Fintype.card G →
      ∃ g : Perm G,∀ s∈S,∀ A∈transport w.toEmbedding D,∀ B∈transport w.toEmbedding D,
        (A.map g.toEmbedding).map s.toEmbedding≠B.map g.toEmbedding) : HasDisjointRightTranslates D G := by
  let S := ((univ : Finset G).erase 1).image (fun a => Equiv.mulRight a)
  have free (s : Perm G) (hs : s∈S) (x : G) : s x≠x := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    intro eq
    exact (mem_erase.mp ha).1 (mul_left_cancel (by simpa using eq : x*a=x*1))
  have cap : S.card≤Fintype.card G := card_image_le.trans (card_le_univ _)
  obtain ⟨g,good⟩ := avoid S free cap
  apply regular_copies_of_clear_label D w non g
  intro a ne
  exact good _ (mem_image_of_mem _ (mem_erase.mpr ⟨ne,mem_univ _⟩))

theorem canonical_full_group {r : ℕ} (hr : 14≤r) :
    ∀ᶠ v : ℕ in atTop,∀ (D : Finset (Finset (Fin v))),D.IsBlockDesign r (2*r) →
      ∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=v → HasDisjointRightTranslates D G := by
  filter_upwards [eventually_avoid_full_list hr,eventually_ge_atTop r] with v law size
  intro D des G _ _ order
  let w : Fin v≃G := Fintype.equivOfCardEq (by rw [Fintype.card_fin,order])
  let T := transport w.toEmbedding D
  have design : T.IsBlockDesign r (2*r) := transport_equiv_design des w
  have thin (A) (ha : A∈T) (B) (hb : B∈T) (ne : A≠B) : (A∩B).card<r := by
    by_contra! large
    exact ne (unique_carrier design large ha hb inter_subset_left inter_subset_right)
  obtain ⟨U,_,sz⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin v))) (show r≤(univ : Finset (Fin v)).card by simpa using size)
  obtain ⟨A,⟨ha,_⟩,_⟩ := des.2 U sz
  exact group_of_clear D w ⟨A,ha⟩ (fun S free cap => law G order T design.1 thin S free (order ▸ cap))

theorem dense_full_group {r : ℕ} (hr : 14≤r) :
    ∀ᶠ v : ℕ in atTop,∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G],Fintype.card G=v →
      ∀ D : Finset (Finset G),packing r (2*r) D →
      ∃ E : Finset (Finset G),D⊆E ∧ packing r (2*r) E ∧ v.choose r≤E.card*((2*r).choose r)^2 ∧
        HasDisjointRightTranslates E G := by
  filter_upwards [eventually_avoid_full_list hr,eventually_ge_atTop (2*r)] with v law size
  intro G _ _ _ order D hD
  obtain ⟨E,sub,good,dense⟩ := dense_extension (by omega) (order ▸ size) hD
  have non : E.Nonempty := by
    by_contra! empty
    rw [empty,card_empty,zero_mul,order] at dense
    have pos := Nat.choose_pos (show r≤v by omega)
    omega
  refine ⟨E,sub,good,order ▸ dense,group_of_clear E (Equiv.refl G) non ?_⟩
  intro S free cap
  have eqv : transport (Equiv.refl G).toEmbedding E=E := by
    ext A
    simp [mem_transport]
  rw [eqv]
  exact law G order E good.1 good.2 S free (order ▸ cap)

/-- On the explicit cyclic group of every sufficiently large order, a partial
critical system of positive packing density has v distinct disjoint translates. -/
theorem dense_cyclic_orders {r : ℕ} (hr : 14≤r) :
    ∀ᶠ v : ℕ in atTop,∃ E : Finset (Finset (Multiplicative (ZMod v))),
      packing r (2*r) E ∧ v.choose r≤E.card*((2*r).choose r)^2 ∧
      HasDisjointRightTranslates E (Multiplicative (ZMod v)) := by
  filter_upwards [dense_full_group hr,eventually_gt_atTop 0] with v h pos
  let : NeZero v := ⟨pos.ne'⟩
  have order : Fintype.card (Multiplicative (ZMod v))=v := (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card v)
  have seed : packing r (2*r) (∅ : Finset (Finset (Multiplicative (ZMod v)))) := by simp [packing]
  obtain ⟨E,_,pk,size,orbit⟩ := h (Multiplicative (ZMod v)) order ∅ seed
  exact ⟨E,pk,size,orbit⟩

#print axioms dense_cyclic_orders
#print axioms canonical_full_group
#print axioms dense_full_group
end
end Erdos722.CriticalOrbitPacking
