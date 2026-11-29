import Green51BoundaryCoordinates
import Green51IntersectingCircuitPairs
import Green51CircuitCoordinateMatching

/-! # A linear four-colouring at the closed rank bound -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical
namespace Green51CircuitBoundary
open Green51GirthFrame Green51CircuitMatching
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

theorem rank_four_closed (D : Finset G) (g : ℕ) (large : 5 ≤ g)
    (rank : 2 * Module.finrank F G ≤ 3 * (g - 1))
    (girth : ∀ R ⊆ D, Odd R.card → (∑ r ∈ R, r) = 0 → g ≤ R.card) :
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
  have ct := contract_family m (show Z ⊆ D from sdiff_subset.trans hd)
    Subtype.val S Q (fun x => x.property) sc qz odd rep
  have gap : 2 * Z.card + 1 ≤ C.card := by omega
  obtain ⟨P, pc, sz, avoid⟩ : ∃ P ⊆ C, P.card=2 ∧ ∀ i, ¬P ⊆ S i := by
    rcases eq_or_lt_of_le gap with tight|slack
    · exact missing_pair C Z S Q tight.symm (by omega) sc qz ct
    · have cap (X : Finset D) (_ : X ⊆ univ) : (X.biUnion S).card ≤ X.card + Z.card :=
        (union_bound S Q X (fun U _ => ct U)).trans (Nat.add_le_add_left
          (card_le_card (biUnion_subset.mpr fun i _ => qz i)) _)
      obtain ⟨W, wc, lower, _, single⟩ := separated_coordinates C (univ : Finset D) S Z.card cap
      obtain ⟨P, pw, sz⟩ := exists_subset_card_eq (show 2 ≤ W.card by omega)
      refine ⟨P, pw.trans wc, sz,?_⟩
      intro i sub
      have bound := (card_le_card (subset_inter sub pw)).trans (single i (mem_univ _))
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

end Green51CircuitBoundary
#print axioms Green51CircuitBoundary.rank_four_closed
