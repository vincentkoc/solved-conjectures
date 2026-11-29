import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Green51IntersectingCircuitPairs

/-! # Three intersecting families on six vertices -/

open Finset
open scoped Classical
namespace Green51SixBlocks
variable {α : Type*} [DecidableEq α]

private theorem pair_through {P : Finset α} (sz : P.card=2) {u : α} (hu : u ∈ P) :
    ∃ v, v ≠ u ∧ P = {u, v} := by
  have n := card_erase_of_mem hu
  obtain ⟨v, h⟩ := card_eq_one.mp (show (P.erase u).card=1 by omega)
  have ne : v ≠ u := by
    have mem : v ∈ P.erase u := h ▸ mem_singleton_self v
    exact (mem_erase.mp mem).1
  exact ⟨v, ne, by rw [← h, insert_erase hu]⟩

/-- Four pairwise intersecting pairs have a common vertex. -/
theorem pair_star (A : Finset (Finset α)) (sz : ∀ P ∈ A, P.card=2)
    (meet : ∀ P ∈ A, ∀ R ∈ A, ¬Disjoint P R) (big : 4 ≤ A.card) :
    ∃ u, ∀ P ∈ A, u ∈ P := by
  classical
  obtain ⟨P, hp, R, hr, diff⟩ := one_lt_card_iff_nontrivial.mp (show 1 < A.card by omega)
  obtain ⟨u, up, ur⟩ := not_disjoint_iff.mp (meet P hp R hr)
  obtain ⟨a, au, ea⟩ := pair_through (sz P hp) up
  obtain ⟨b, bu, eb⟩ := pair_through (sz R hr) ur
  subst P R
  have ab : a ≠ b := by grind
  by_contra! absence
  obtain ⟨Q, hq, uq⟩ := absence u
  have hits (x : α) (hx : {u, x} ∈ A) : x ∈ Q := by
    obtain ⟨v, h, vq⟩ := not_disjoint_iff.mp (meet _ hx _ hq)
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl|rfl
    · exact (uq vq).elim
    · exact vq
  have qa := hits a hp
  have qb := hits b hr
  have eql : {a, b} = Q := eq_of_subset_of_card_le (insert_subset qa (singleton_subset_iff.mpr qb))
    (by rw [sz Q hq, card_pair ab])
  have hab : {a, b} ∈ A := by rw [eql]; exact hq
  have sub : A ⊆ ({u, a, b} : Finset α).powersetCard 2 := by
    intro T ht
    refine mem_powersetCard.mpr ⟨?_, sz T ht⟩
    obtain ⟨x, y, xy, rfl⟩ := card_eq_two.mp (sz T ht)
    have t0 := not_disjoint_iff.mp (meet _ ht _ hp)
    have t1 := not_disjoint_iff.mp (meet _ ht _ hr)
    have t2 := not_disjoint_iff.mp (meet _ ht _ hab)
    simp only [mem_insert, mem_singleton] at t0 t1 t2
    intro z hz
    simp only [mem_insert, mem_singleton] at hz ⊢
    grind only
  have bound := card_le_card sub
  have us : u ∉ ({a, b} : Finset α) := by simp [Ne.symm au, Ne.symm bu]
  rw [card_powersetCard, card_insert_of_notMem us, card_pair ab] at bound
  change A.card ≤ 3 at bound
  omega
end Green51SixBlocks

open Finset
open scoped Classical
namespace Green51SixBlocks
variable {β : Type*} [DecidableEq β]

/-- On six vertices, even three intersecting families cannot cover every pair. -/
theorem no_three (Z : Finset β) (three : Z.card=3) (A : β → Finset (Finset (Fin 6)))
    (sizes : ∀ z ∈ Z, ∀ P ∈ A z, P.card=2)
    (meet : ∀ z ∈ Z, ∀ P ∈ A z, ∀ R ∈ A z, ¬Disjoint P R)
    (cov : (univ : Finset (Fin 6)).powersetCard 2 ⊆ Z.biUnion A) : False := by
  classical
  obtain ⟨z, hz, large⟩ : ∃ z ∈ Z, 4 ≤ (A z).card := by
    by_contra! small
    have h := (card_le_card cov).trans (card_biUnion_le_card_mul Z A 3 (fun i hi => by have := small i hi; omega))
    rw [three, card_powersetCard, card_univ, Fintype.card_fin] at h
    change 15 ≤ 9 at h
    omega
  obtain ⟨a, star⟩ := pair_star (A z) (sizes z hz) (meet z hz) large
  let C := (univ : Finset (Fin 6)).erase a
  have count : C.card=5 := by simp [C]
  let f : Fin 5 ↪ Fin 6 := (C.equivFinOfCardEq count).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let E (v : β) := (univ : Finset (Fin 5)).powersetCard 2 |>.filter fun P => P.map f ∈ A v
  have cc : (Z.erase z).card=2 := by rw [card_erase_of_mem hz, three]
  apply Green51CircuitBoundary.kneser_count (Z.erase z) (by omega : 5=2 * (Z.erase z).card + 1) (by decide) E
  · intro v hv P hp
    exact (mem_powersetCard.mp (mem_filter.mp hp).1).2
  · intro v hv P hp R hr dl
    exact meet v (mem_of_mem_erase hv) _ (mem_filter.mp hp).2 _ (mem_filter.mp hr).2 ((disjoint_map f).mpr dl)
  · intro P hp
    have pc : P.map f ∈ (univ : Finset (Fin 6)).powersetCard 2 :=
      mem_powersetCard.mpr ⟨subset_univ _, by simpa using (mem_powersetCard.mp hp).2⟩
    obtain ⟨v, hv, member⟩ := mem_biUnion.mp (cov pc)
    have ne : v ≠ z := by
      rintro rfl
      obtain ⟨i, _, eq⟩ := mem_map.mp (star _ member)
      have h : f i ∈ C := ((C.equivFinOfCardEq count).symm i).property
      rw [eq] at h
      exact notMem_erase a univ h
    exact mem_biUnion.mpr ⟨v, mem_erase.mpr ⟨ne, hv⟩, mem_filter.mpr ⟨hp, member⟩⟩

end Green51SixBlocks
#print axioms Green51SixBlocks.pair_star
#print axioms Green51SixBlocks.no_three
