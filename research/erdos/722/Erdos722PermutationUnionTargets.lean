import Erdos722PointedInvariantCensus

/-! Single-permutation and list bounds for the supports of translated blocks. -/
namespace Erdos722.CriticalDirections
open Finset Equiv
open scoped Classical
noncomputable section
variable {X I : Type*} [Fintype X] [DecidableEq X]

def pointRows (F : Finset (Finset X)) (x : X) := F.filter (fun U => x∈U)

omit [Fintype X] in
theorem list_card (S : Finset I) (F : I → Finset (Finset X)) (b : ℕ)
    (h : ∀ i∈S,(F i).card≤b) : (S.biUnion F).card≤S.card*b := by
  simpa using card_biUnion_le.trans (sum_le_sum h)

omit [Fintype X] in
theorem list_point_card (S : Finset I) (F : I → Finset (Finset X)) (b : ℕ) (x : X)
    (h : ∀ i∈S,(pointRows (F i) x).card≤b) : (pointRows (S.biUnion F) x).card≤S.card*b := by
  have sub : pointRows (S.biUnion F) x ⊆ S.biUnion (fun i => pointRows (F i) x) := by
    intro U hu
    obtain ⟨q,hx⟩ := mem_filter.mp hu
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp q
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hu,hx⟩⟩
  exact (card_le_card sub).trans (list_card S _ b h)

def ksets (k : ℕ) := (univ : Finset X).powersetCard k

omit [DecidableEq X] in
theorem ksets_card (k : ℕ) : (ksets (X:=X) k).card ≤ (Fintype.card X)^k := by
  simpa [ksets] using Nat.choose_le_pow (Fintype.card X) k

theorem ksets_point_card (k : ℕ) (x : X) :
    (pointRows (ksets k) x).card≤(Fintype.card X)^(k-1) := by
  apply le_trans _ (ksets_card (X:=X) (k-1))
  apply card_le_card_of_injOn (fun U => U.erase x)
  · intro U hu
    obtain ⟨hk,hx⟩ := mem_filter.mp hu
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_erase_of_mem hx,(mem_powersetCard.mp hk).2]⟩
  · intro U hu V hv e
    exact erase_injOn' x (mem_filter.mp hu).2 (mem_filter.mp hv).2 e

def unionTargets (s : Perm X) (k t : ℕ) : Finset (Finset X) :=
  ((ksets k).filter (fun U => (U ∩ U.map s.toEmbedding).card=t)).image
    (fun U => U ∪ U.map s.toEmbedding)

theorem mem_unionTargets {s : Perm X} {k t : ℕ} {W : Finset X} :
    W ∈ unionTargets s k t ↔ ∃ U : Finset X, U.card=k ∧
      (U ∩ U.map s.toEmbedding).card=t ∧ U ∪ U.map s.toEmbedding=W := by
  simp [unionTargets,ksets,and_assoc]

theorem unionTargets_uniform {s : Perm X} {k t : ℕ} {W : Finset X}
    (h : W ∈ unionTargets s k t) : W.card=2*k-t := by
  obtain ⟨U,hu,ht,rfl⟩ := mem_unionTargets.mp h
  have e := card_union_add_card_inter U (U.map s.toEmbedding)
  rw [ht,card_map,hu] at e
  omega

theorem unionTargets_card (s : Perm X) (k t : ℕ) :
    (unionTargets s k t).card ≤ (Fintype.card X)^k :=
  card_image_le.trans ((card_le_card (filter_subset ..)).trans (ksets_card k))

theorem unionTargets_point_card (s : Perm X) (k t : ℕ) (x : X) :
    (pointRows (unionTargets s k t) x).card ≤ 2*(Fintype.card X)^(k-1) := by
  let F := pointRows (ksets k) x ∪ pointRows (ksets k) (s.symm x)
  have sub : pointRows (unionTargets s k t) x ⊆ F.image (fun U => U∪U.map s.toEmbedding) := by
    intro W hw
    obtain ⟨h,hx⟩ := mem_filter.mp hw
    obtain ⟨U,ku,_,rfl⟩ := mem_unionTargets.mp h
    apply mem_image_of_mem
    have uk : U ∈ ksets k := mem_powersetCard.mpr ⟨subset_univ _,ku⟩
    rcases mem_union.mp hx with hx|hx
    · exact mem_union_left _ (mem_filter.mpr ⟨uk,hx⟩)
    · obtain ⟨y,hy,he⟩ := mem_map.mp hx
      exact mem_union_right _ (mem_filter.mpr ⟨uk,by simpa [←he] using hy⟩)
  have lim := (card_union_le (pointRows (ksets k) x) (pointRows (ksets k) (s.symm x))).trans
    (Nat.add_le_add (ksets_point_card k x) (ksets_point_card k (s.symm x)))
  exact (card_le_card sub).trans (card_image_le.trans (lim.trans_eq (by rw [two_mul])))

#print axioms list_card
#print axioms list_point_card
#print axioms ksets_card
#print axioms ksets_point_card
#print axioms mem_unionTargets
#print axioms unionTargets_uniform
#print axioms unionTargets_card
#print axioms unionTargets_point_card
end
end Erdos722.CriticalDirections
