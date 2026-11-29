import Green51SixBlockFamilies

/-! # Disjoint matching edges supply distinct circuit coordinates -/

open Finset Green51CircuitMatching Green53ParityThreshold
namespace Green51SixBlocks
variable {ι α β κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] [DecidableEq β]

def blockVertex (f : ι × Site ↪ α) (b : ι) : Site ↪ α :=
  ⟨fun j => f (b, j), fun _ _ h => congrArg Prod.snd (f.injective h)⟩

def pairImage (f : ι × Site ↪ α) (p : Row ι) : Finset α :=
  (endpoints p.2).map (blockVertex f p.1)

theorem pair_image_card (f : ι × Site ↪ α) (p : Row ι) : (pairImage f p).card=2 := by
  rw [pairImage, card_map, endpoints_card]

private theorem pair_separation (f : ι × Site ↪ α) (T : Finset (Row ι)) (hm : IsBlockMatching T) :
    (↑T : Set (Row ι)).PairwiseDisjoint (pairImage f) := by
  rintro ⟨b, i⟩ hi ⟨c, j⟩ hj ne
  apply disjoint_left.mpr
  intro z hz h'z
  obtain ⟨u, hu, eq⟩ := mem_map.mp hz
  obtain ⟨v, hv, eq'⟩ := mem_map.mp h'z
  have both : (b, u)=(c, v) := f.injective (eq.trans eq'.symm)
  have bc := congrArg Prod.fst both
  have uv := congrArg Prod.snd both
  change b=c at bc
  change u=v at uv
  subst c v
  exact disjoint_left.mp (hm b i j hi hj (fun h => ne (h ▸ rfl))) hu hv

/-- Distinct edges retain both endpoint coordinates in their binary sum. -/
theorem endpoint_weight (f : ι × Site ↪ α) (W : Finset α) (S : Row ι → Finset α)
    (exactPair : ∀ p, S p ∩ W = pairImage f p)
    (T : Finset (Row ι)) (hm : IsBlockMatching T) : 2 * T.card ≤ (bits S T).card := by
  have dj := pair_separation f T hm
  have sub : T.biUnion (pairImage f) ⊆ bits S T := by
    intro z hz
    obtain ⟨p, hp, zp⟩ := mem_biUnion.mp hz
    have zw := (mem_inter.mp (exactPair p ▸ zp)).2
    have pos := (mem_inter.mp (exactPair p ▸ zp)).1
    have other (q : Row ι) (hq : q ∈ T) (ne : q ≠ p) : z ∉ S q := by
      intro zq
      apply disjoint_left.mp (dj hq hp ne) _ zp
      rw [← exactPair]
      exact mem_inter.mpr ⟨zq, zw⟩
    have value := bits_indicator S T z
    rw [sum_eq_single p (fun q hq nq => if_neg (other q hq nq)) (fun abs => (abs hp).elim), if_pos pos] at value
    by_contra nh
    rw [if_neg nh] at value
    exact zero_ne_one value
  have h := card_le_card sub
  rwa [card_biUnion dj, show (∑ p ∈ T, (pairImage f p).card)=2 * T.card by simp [pair_image_card, mul_comm]] at h

/-- Select a circuit row that realizes each edge of each retained block. -/
theorem pick_rows (C W : Finset α) (wc : W ⊆ C) (S : κ → Finset α)
    (pairs : ∀ P ⊆ C, P.card=2 → ∃ i, P ⊆ S i) (clean : ∀ i, (S i ∩ W).card ≤ 2)
    (f : ι × Site ↪ α) (inside : ∀ j, f j ∈ W) :
    ∃ v : Row ι → κ, ∀ p, S (v p) ∩ W = pairImage f p := by
  have sub (p : Row ι) : pairImage f p ⊆ W := by
    intro z hz
    obtain ⟨u, _, rfl⟩ := mem_map.mp hz
    exact inside (p.1, u)
  choose v hv using fun p => pairs (pairImage f p) ((sub p).trans wc) (pair_image_card f p)
  exact ⟨v, fun p => (eq_of_subset_of_card_le (subset_inter (hv p) (sub p)) ((clean _).trans_eq (pair_image_card f p).symm)).symm⟩

end Green51SixBlocks
#print axioms Green51SixBlocks.blockVertex
#print axioms Green51SixBlocks.pairImage
#print axioms Green51SixBlocks.pair_image_card
#print axioms Green51SixBlocks.endpoint_weight
#print axioms Green51SixBlocks.pick_rows
