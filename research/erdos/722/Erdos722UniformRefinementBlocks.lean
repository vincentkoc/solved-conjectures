import Erdos722TransportedRefinements
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm

/-! # The exact inclusion probability of a local block under a uniform relabelling -/
namespace Erdos722.BlockRefinements
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem exists_perm_map (A B : Finset X) (card : A.card=B.card) :
    ∃ g : Equiv.Perm X,A.map g.toEmbedding=B := by
  let e : A ≃ B := Fintype.equivOfCardEq (by simpa using card)
  refine ⟨e.extendSubtype,eq_of_subset_of_card_le ?_ (by simpa using card.ge)⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  exact e.extendSubtype_mem y hy

def hits (D : Finset (Finset X)) (C : Finset X) : ℕ :=
  ∑ g : Equiv.Perm X, if C∈transport g.toEmbedding D then 1 else 0

theorem hits_eq (D : Finset (Finset X)) {A B : Finset X} (card : A.card=B.card) :
    hits D A=hits D B := by
  obtain ⟨u,rfl⟩ := exists_perm_map A B card
  unfold hits
  apply Fintype.sum_equiv (Equiv.mulLeft u)
  intro g
  have eq : A.map u.toEmbedding ∈ transport ((Equiv.mulLeft u) g).toEmbedding D ↔
      A∈transport g.toEmbedding D := by
    constructor
    · intro h
      obtain ⟨S,hs,e⟩ := mem_transport.mp h
      have same : (S.map g.toEmbedding).map u.toEmbedding=A.map u.toEmbedding := by
        rw [map_map];exact e
      exact mem_transport.mpr ⟨S,hs,(map_injective u.toEmbedding) same⟩
    · intro h
      obtain ⟨S,hs,e⟩ := mem_transport.mp h
      exact mem_transport.mpr ⟨S,hs,by rw [←e,map_map];rfl⟩
  simp only [eq]

theorem hits_total (D : Finset (Finset X)) (k : ℕ) (uniform : ∀ B∈D,B.card=k) :
    (∑ C∈(univ : Finset X).powersetCard k,hits D C)=Fintype.card (Equiv.Perm X)*D.card := by
  unfold hits
  rw [sum_comm]
  have row (g : Equiv.Perm X) : (∑ C∈(univ : Finset X).powersetCard k,
      if C∈transport g.toEmbedding D then 1 else 0) = D.card := by
    have sub : transport g.toEmbedding D ⊆ (univ : Finset X).powersetCard k := by
      intro C h
      obtain ⟨B,hB,rfl⟩ := mem_transport.mp h
      exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,uniform B hB]⟩
    rw [←sum_filter]
    simp [filter_mem_eq_inter,inter_eq_right.mpr sub]
  calc _ = ∑ _g : Equiv.Perm X,D.card := sum_congr rfl fun g _ => row g
       _ = _ := by simp

/-- Every k-subset is hit equally often, with the denominator given by the full k-shadow. -/
theorem hit_fraction (D : Finset (Finset X)) {C : Finset X} {k : ℕ} (hc : C.card=k)
    (uniform : ∀ B∈D,B.card=k) :
    (Fintype.card X).choose k * hits D C = Fintype.card (Equiv.Perm X)*D.card := by
  rw [←hits_total D k uniform]
  calc _ = ∑ _T∈(univ : Finset X).powersetCard k,hits D C := by simp
       _ = _ := sum_congr rfl fun T hT => hits_eq D (hc.trans (mem_powersetCard.mp hT).2.symm)

#print axioms hits_eq
#print axioms hit_fraction
end
end Erdos722.BlockRefinements
