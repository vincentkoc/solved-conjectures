import Green51ClosedCircuitRank
import Green51ResidualCircuitTriples
import Green51CircuitBlockEdges
import Green51SixBlockExpansion

/-! # A fixed improvement in the odd-circuit rank bound -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical
namespace Green51SixBlocks
open Green51GirthFrame Green51CircuitMatching Green51CircuitBoundary
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

private theorem six_embedding (W : Finset G) :
    ∃ f : Fin (W.card / 6) × Site ↪ G, ∀ j, f j ∈ W := by
  have card : Fintype.card (Fin (W.card / 6) × Site) ≤ Fintype.card W := by
    simp only [Site, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  exact ⟨e.trans (Function.Embedding.subtype _), fun j => (e j).property⟩

/-- A linear four-colouring above an odd-girth to rank ratio strictly below two thirds. -/
theorem rank_four (D : Finset G) (g : ℕ) (large : 0 < g)
    (rank : 86430 * Module.finrank F G + 205274 < 129646 * g)
    (girth : ∀ R ⊆ D, Odd R.card → (∑ r ∈ R, r)=0 → g ≤ R.card) :
    ∃ f : G →ₗ[F] F × F, ∀ x ∈ D, f x ≠ 0 := by
  classical
  rcases choose_circuit D with ⟨f, one⟩|⟨C, m⟩
  · exact ⟨f.prod 0, fun x hx h => one_ne_zero ((one x hx).symm.trans (congrArg Prod.fst h))⟩
  have gl := girth C m.1 m.2.1 m.2.2.1
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨H, bh, hd, ih, hr, reps⟩ := coordinates m hp
  let Z := H \ C.erase p
  have eq : Z.card + (C.erase p).card = H.card := card_sdiff_add_card_eq_card bh
  rw [card_erase_of_mem hp] at eq
  choose Q qz S sc odd rep using fun x : D => reps x.val x.property
  have zd : Z ⊆ D := sdiff_subset.trans hd
  have ct := contract_family m zd Subtype.val S Q (fun x => x.property) sc qz odd rep
  have cap (X : Finset D) : (X.biUnion S).card ≤ X.card + Z.card :=
    (union_bound S Q X (fun U _ => ct U)).trans (Nat.add_le_add_left
      (card_le_card (biUnion_subset.mpr fun i _ => qz i)) _)
  obtain ⟨P, pc, sz, avoid⟩ : ∃ P ⊆ C, P.card=2 ∧ ∀ i, ¬P ⊆ S i := by
    by_contra! pairs
    obtain ⟨W, wc, lower, clean⟩ := clean_triples C S Z.card pairs cap
    let B := W.card / 6
    obtain ⟨f, inside⟩ := six_embedding W
    obtain ⟨v, exactPair⟩ := pick_rows C W wc S pairs clean f inside
    let labels (b : Fin B) (e : Edge) := Q (v ⟨b, e⟩)
    have incl (b : Fin B) (e : Edge) : labels b e ⊆ Z := qz _
    have expand : Expands labels := by
      intro T matchT
      have lem := contract_family m zd (fun r : Row (Fin B) => (v r).val)
        (fun r => S (v r)) (fun r => Q (v r)) (fun r => (v r).property)
        (fun r => sc _) (fun r => qz _) (fun r => odd _) (fun r => rep _) T
      have weights := endpoint_weight f W (fun r => S (v r)) exactPair T matchT
      have budget : 2 * T.card ≤ T.card + (bits (fun r : Row (Fin B) => Q (v r)) T).card := weights.trans lem
      change T.card ≤ (bits (fun r : Row (Fin B) => Q (v r)) T).card
      omega
    have bound := six_block_bound Z labels incl expand
    have supply := (excess_controls_shared Z labels incl expand).1
    simp only [Fintype.card_fin] at bound supply
    have rem : W.card ≤ 6 * B + 5 := by dsimp [B]; omega
    omega
  obtain ⟨i, j, ne, rfl⟩ := card_eq_two.mp sz
  obtain ⟨f, _, fi⟩ := read_any m hp bh ih (pc (mem_insert_self _ _))
  obtain ⟨l, _, lj⟩ := read_any m hp bh ih (pc (mem_insert_of_mem (mem_singleton_self _)))
  refine ⟨f.prod l,?_⟩
  intro x hx zero
  let d : D := ⟨x, hx⟩
  have a := fi (S d) (Q d) (sc d) (qz d) (odd d)
  have b := lj (S d) (Q d) (sc d) (qz d) (odd d)
  rw [rep d] at a b
  have za : f d.val = 0 := congrArg Prod.fst zero
  have zb : l d.val = 0 := congrArg Prod.snd zero
  rw [za] at a
  rw [zb] at b
  have hi : i ∈ S d := by by_contra h; simp [h] at a
  have hj : j ∈ S d := by by_contra h; simp [h] at b
  exact avoid d (insert_subset hi (singleton_subset_iff.mpr hj))

end Green51SixBlocks
#print axioms Green51SixBlocks.rank_four
