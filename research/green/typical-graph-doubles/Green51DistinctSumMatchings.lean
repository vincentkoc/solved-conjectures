import Green51MatchingColorChoices
import Green51DifferencePairFibers
import Green51SparseFlatWedges

/-! # A representative edge for every covered nonzero sum -/

open scoped Pointwise

open Finset Green51SparseFlatMatchings
namespace Green51TypicalGraphDoubles
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]

theorem representative_edges {S U : Finset V} (hit : U ⊆ S+S) :
    ∃ E ⊆ sum_edges S U, Set.InjOn (fun w : Finset V => ∑ x ∈ w, x) E ∧ U.card ≤ E.card+1 := by
  classical
  let g := fun w : Finset V => ∑ x ∈ w, x
  have sur : (↑(sum_edges S U) : Set (Finset V)).SurjOn g (U.erase 0) := by
    intro z hz
    obtain ⟨ne,hu⟩ := mem_erase.mp hz
    obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp (hit hu)
    have ab : a≠b := by intro same;exact ne (by simpa [←eq,same,ZModModule.add_self])
    have s : g {a,b}=z := by simpa [g,ab] using eq
    have su : g {a,b}∈U := s.symm ▸ hu
    exact ⟨{a,b},mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),by simp [ab]⟩,su⟩,s⟩
  obtain ⟨E,hE,inj,image⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ sur
  refine ⟨E,hE,inj,?_⟩
  have card := (card_image_of_injOn inj).symm.trans (congrArg Finset.card image)
  by_cases yes : 0∈U
  · rw [card_erase_of_mem yes] at card
    omega
  · rw [erase_eq_of_notMem yes] at card
    omega

theorem labeled_alternative {X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    (e : V ≃ X × Y) (U : Finset V) (f : X → Y) (b t : ℕ)
    (room : 3*b^2+t+1 ≤ U.card) (cover : U ⊆ sample e f + sample e f) :
    f ∈ crowding e U b ∨ f ∈ packing_hits e (wedge_set (sum_edges univ U)) b ∨
      f ∈ rainbow_hits e (sum_edges univ U) (fun w => ∑ x ∈ w, x) U t := by
  classical
  by_cases hc : f ∈ crowding e U b
  · exact Or.inl hc
  right
  let S := sample e f
  obtain ⟨E,subE,inj,capacity⟩ := representative_edges cover
  have deg (v : V) : (E.filter (v ∈ ·)).card ≤ b := by
    have small : ¬ b ≤ ((U.image (· - v)) ∩ S).card := fun h =>
      hc (mem_biUnion.mpr ⟨v,mem_univ _,many_in_mem h⟩)
    exact (card_le_card (filter_subset_filter _ subE)).trans ((incident_bound S U v).trans (by omega))
  obtain ⟨W,hW,sepW,M,hM,sepM,le⟩ :=
    packing_decomposition E b (fun w hw => (edge_shape (subE hw)).2.1) deg
  have sub : E ⊆ sum_edges univ U := subE.trans (edge_mono (subset_univ _))
  by_cases big : b ≤ W.card
  · exact Or.inl (packing_mem (hW.trans (wedge_mono sub)) sepW big
      (fun w hw => wedge_support (wedge_mono subE (hW hw))))
  · have lost : W.card*3*b ≤ 3*b^2 := by
      have cmp := Nat.mul_le_mul_right b (Nat.mul_le_mul_right 3 (Nat.le_of_not_ge big))
      nlinarith
    apply Or.inr (rainbow_mem (hM.trans sub) sepM (by omega) _ _ _)
    · exact fun w hw => (edge_shape (subE (hM hw))).1
    · exact fun w hw => (edge_shape (subE (hM hw))).2.2
    · exact fun _ hx _ hy => inj (hM hx) (hM hy)

end Green51TypicalGraphDoubles

#print axioms Green51TypicalGraphDoubles.representative_edges
#print axioms Green51TypicalGraphDoubles.labeled_alternative
