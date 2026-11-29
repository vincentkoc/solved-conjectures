import Green51CircuitUnionBudget
import Green51CircuitCoordinateMatching
import Green51ReadCircuitCoordinates

/-! # Projecting directions onto circuit coordinates with at most one zero -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical
namespace Green51CircuitMatching
open Green51GirthFrame
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

/-- In a common family of marked coordinates, each direction has at most one zero.
The circuit itself realizes all ones and every single zero. -/
theorem projected_circuit {D C : Finset G} (m : ShortestOddCircuit D C) {p : G} (hp : p ∈ C) (e : ℕ)
    (rank : Module.finrank F G ≤ C.card - 1 + e) :
    ∃ W ⊆ C.erase p, C.card - 1 ≤ W.card + 2 * e ∧ Even W.card ∧
      ∃ f : G →ₗ[F] (W → F), (∀ c ∈ C, ∀ i : W, f c i = if c = i.val then 0 else 1) ∧
        ∀ x ∈ D, (W.filter fun i => ∃ h : i ∈ W, f x ⟨i, h⟩ = 0).card ≤ 1 := by
  classical
  let B := C.erase p
  obtain ⟨H, bh, hd, ih, hRank, reps⟩ := coordinates m hp
  let Z := H \ B
  have bcard : B.card = C.card - 1 := card_erase_of_mem hp
  have zcard := card_sdiff_add_card_eq_card bh
  have zsmall : Z.card ≤ e := by change Z.card + B.card = H.card at zcard; omega
  have zd : Z ⊆ D := sdiff_subset.trans hd
  choose Q qz S sc odd rep using fun x : D => reps x.val x.property
  have cap (X : Finset D) (_ : X ⊆ univ) : (X.biUnion S).card ≤ X.card + e := by
    apply (le_trans · (Nat.add_le_add_left zsmall _))
    exact circuit_union m zd X Subtype.val S Q (fun i _ => i.property) (fun i _ => sc i)
      (fun i _ => qz i) (fun i _ => odd i) (fun i _ => rep i)
  obtain ⟨W, wb, lower, even, single⟩ := separated_coordinates B (univ : Finset D) S e cap
  choose f fc read using fun i : W => read_mark m hp bh ih (wb i.property)
  let L := LinearMap.pi f
  have evenC := m.2.1
  rw [Nat.odd_iff] at evenC
  have wsum := card_sdiff_add_card_eq_card wb
  refine ⟨W, wb, bcard ▸ lower, ?_, L, fun c hc i => fc i c hc, ?_⟩
  · rw [Nat.even_iff] at even ⊢; omega
  · intro x hx
    let d : D := ⟨x, hx⟩
    have subset : (W.filter fun i => ∃ h : i ∈ W, L x ⟨i, h⟩ = 0) ⊆ S d ∩ W := by
      intro i hi
      obtain ⟨iw, w, zero⟩ := mem_filter.mp hi
      refine mem_inter.mpr ⟨?_, iw⟩
      let a : W := ⟨i, w⟩
      have value := read a (S d) (Q d) (sc d) (qz d) (odd d)
      rw [rep d] at value
      change f a d.val = 0 at zero
      rw [zero] at value
      by_contra outside
      simp [a, outside] at value
    exact (card_le_card subset).trans (single d (mem_univ _))

theorem rank_four_colouring (D : Finset G) (g : ℕ)
    (rank : 2 * Module.finrank F G < 3 * (g - 1))
    (girth : ∀ R ⊆ D, Odd R.card → (∑ r ∈ R, r) = 0 → g ≤ R.card) :
    ∃ f : G →ₗ[F] F × F, ∀ x ∈ D, f x ≠ 0 := by
  classical
  rcases choose_circuit D with ⟨f, one⟩|⟨C, m⟩
  · exact ⟨f.prod 0, fun x hx h => one_ne_zero ((one x hx).symm.trans (congrArg Prod.fst h))⟩
  have gl := girth C m.1 m.2.1 m.2.2.1
  have pos : 0 < C.card := by have o := m.2.1; rw [Nat.odd_iff] at o; omega
  obtain ⟨p, hp⟩ := card_pos.mp pos
  let e := Module.finrank F G - (C.card - 1)
  obtain ⟨W, _, lower, even, L, _, one⟩ := projected_circuit m hp e (by dsimp [e]; omega)
  have two : 2 ≤ W.card := by rw [Nat.even_iff] at even; dsimp [e] at lower; omega
  obtain ⟨P, sub, sz⟩ := exists_subset_card_eq two
  obtain ⟨i, j, ne, rfl⟩ := card_eq_two.mp sz
  let a : W := ⟨i, sub (mem_insert_self _ _)⟩
  let b : W := ⟨j, sub (mem_insert_of_mem (mem_singleton_self _))⟩
  let f := (LinearMap.proj a : (W → F) →ₗ[F] F).comp L
  let l := (LinearMap.proj b : (W → F) →ₗ[F] F).comp L
  refine ⟨f.prod l,?_⟩
  intro x xd h
  have ia : L x a = 0 := congrArg Prod.fst h
  have jb : L x b = 0 := congrArg Prod.snd h
  have both : {i, j} ⊆ W.filter fun i => ∃ w : i ∈ W, L x ⟨i, w⟩ = 0 :=
    insert_subset (mem_filter.mpr ⟨a.property, a.property, ia⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨b.property, b.property, jb⟩))
  have le := (card_le_card both).trans (one x xd)
  rw [card_pair ne] at le
  omega

end Green51CircuitMatching
#print axioms Green51CircuitMatching.projected_circuit
#print axioms Green51CircuitMatching.rank_four_colouring
