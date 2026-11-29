import Green51CircuitUnionBudget

/-! # Equality in the circuit support budget -/

open Finset
open scoped Classical
namespace Green51CircuitBoundary
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Pair off an even set of coordinates and choose one witness for each pair. -/
theorem cover_even (C : Finset α) (S : ι → Finset α)
    (pair : ∀ P ⊆ C, P.card = 2 → ∃ i, P ⊆ S i)
    (B : Finset α) (sub : B ⊆ C) (even : Even B.card) :
    ∃ T : Finset ι, 2 * T.card ≤ B.card ∧ B ⊆ T.biUnion S := by
  classical
  induction B using Finset.strongInduction with
  | H B ih =>
    by_cases empty : B = ∅
    · exact ⟨∅, by simp [empty], by simp [empty]⟩
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    obtain ⟨P, pb, sz⟩ := exists_subset_card_eq (show 2 ≤ B.card by rw [Nat.even_iff] at even; omega)
    let R := B \ P
    have split : R.card + 2 = B.card := sz ▸ card_sdiff_add_card_eq_card pb
    have less : R ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun eq => by rw [eq] at split; omega⟩
    have ev : Even R.card := by rw [Nat.even_iff] at even ⊢; omega
    obtain ⟨T, card, cover⟩ := ih R less (sdiff_subset.trans sub) ev
    obtain ⟨i, row⟩ := pair P (pb.trans sub) sz
    refine ⟨insert i T, by have := card_insert_le i T; omega, ?_⟩
    intro x hx
    rw [biUnion_insert]
    by_cases inside : x ∈ P
    · exact mem_union_left _ (row inside)
    · exact mem_union_right _ (cover (mem_sdiff.mpr ⟨hx, inside⟩))

/-- At the limiting dimension budget, any three coordinates in one row save one witness too many. -/
theorem rows_at_most_two {C : Finset α} {S : ι → Finset α} {e : ℕ}
    (size : C.card = 2 * e + 1) (sub : ∀ i, S i ⊆ C)
    (pair : ∀ P ⊆ C, P.card = 2 → ∃ i, P ⊆ S i)
    (budget : ∀ T : Finset ι, (T.biUnion S).card ≤ T.card + e) (i : ι) : (S i).card ≤ 2 := by
  classical
  by_contra! large
  obtain ⟨P, ps, sz⟩ := exists_subset_card_eq (show 3 ≤ (S i).card by omega)
  have pc := ps.trans (sub i)
  let R := C \ P
  have split : R.card + 3 = C.card := sz ▸ card_sdiff_add_card_eq_card pc
  obtain ⟨T, small, cover⟩ := cover_even C S pair R sdiff_subset (by rw [Nat.even_iff]; omega)
  have full : C ⊆ (insert i T).biUnion S := by
    rw [biUnion_insert]
    intro x hx
    by_cases h : x ∈ P
    · exact mem_union_left _ (ps h)
    · exact mem_union_right _ (cover (mem_sdiff.mpr ⟨hx, h⟩))
  have bound := (card_le_card full).trans (budget (insert i T))
  have := card_insert_le i T
  omega
end Green51CircuitBoundary

open Finset Green51CircuitMatching
open scoped Classical
namespace Green51CircuitBoundary
variable {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]

theorem tight_subfamily (S : ι → Finset α) (Q : ι → Finset β) (T : Finset ι)
    (h : ∀ U ⊆ T, (bits S U).card ≤ U.card + (bits Q U).card)
    (tight : (T.biUnion S).card = T.card + (T.biUnion Q).card)
    {U : Finset ι} (ut : U ⊆ T) : (bits S U).card = U.card + (bits Q U).card := by
  classical
  apply le_antisymm (h U ut)
  by_contra! strict
  have lt := sum_lt_sum (s := T.powerset) (fun V hv => h V (mem_powerset.mp hv))
    ⟨U, mem_powerset.mpr ut, strict⟩
  have sing := mean_support (fun i : ι => {i}) T
  have eq : T.biUnion (fun i => {i}) = T := by ext i; simp
  simp only [bits_singleton, eq] at sing
  have l := mean_support S T
  rw [tight, Nat.mul_add, ← mean_support Q T, ← sing] at l
  rw [sum_add_distrib] at lt
  omega

theorem singleton_tight (S : ι → Finset α) (Q : ι → Finset β) (T : Finset ι)
    (h : ∀ U ⊆ T, (bits S U).card ≤ U.card + (bits Q U).card)
    (tight : (T.biUnion S).card = T.card + (T.biUnion Q).card)
    {i : ι} (hi : i ∈ T) : (S i).card = 1 + (Q i).card := by
  have eq := tight_subfamily S Q T h tight (singleton_subset_iff.mpr hi)
  have a : bits S {i} = S i := by ext x; simp [bits, Finset.mem_symmDiff]
  have b : bits Q {i} = Q i := by ext x; simp [bits, Finset.mem_symmDiff]
  simpa only [a, b, card_singleton] using eq

end Green51CircuitBoundary

open Finset Green51CircuitMatching
open scoped Classical
namespace Green51CircuitBoundary
variable {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]

theorem pair_label {C : Finset α} {Z : Finset β} (S : ι → Finset α) (Q : ι → Finset β)
    (room : C.card = 2 * Z.card + 1) (qz : ∀ i, Q i ⊆ Z)
    (pairs : ∀ P ⊆ C, P.card = 2 → ∃ i, P ⊆ S i)
    (contract : ∀ U : Finset ι, (bits S U).card ≤ U.card + (bits Q U).card)
    (i : ι) (pc : S i ⊆ C) (two : (S i).card = 2) : (Q i).card = 1 := by
  classical
  obtain ⟨a, ha⟩ : (C \ S i).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset pc]
    have := card_le_card pc
    omega
  let R := (C \ S i).erase a
  have split : R.card + 3 = C.card := by
    dsimp [R]
    rw [card_erase_of_mem ha, card_sdiff_of_subset pc, two]
    have := card_pos.mpr (show (C \ S i).Nonempty from ⟨a, ha⟩)
    rw [card_sdiff_of_subset pc, two] at this
    omega
  have rc : R ⊆ C := (erase_subset _ _).trans sdiff_subset
  obtain ⟨T, small, cover⟩ := cover_even C S pairs R rc (by rw [Nat.even_iff]; omega)
  let X := insert i T
  have sub : C.erase a ⊆ X.biUnion S := by
    rw [biUnion_insert]
    intro x hx
    obtain ⟨ne, hc⟩ := mem_erase.mp hx
    by_cases h : x ∈ S i
    · exact mem_union_left _ h
    · exact mem_union_right _ (cover (mem_erase.mpr ⟨ne, mem_sdiff.mpr ⟨hc, h⟩⟩))
  have lo := card_le_card sub
  rw [card_erase_of_mem (mem_sdiff.mp ha).1] at lo
  have upper := union_bound S Q X (fun U _ => contract U)
  have limited := card_le_card (biUnion_subset.mpr (fun j (_ : j ∈ X) => qz j))
  have xc : X.card ≤ T.card + 1 := card_insert_le _ _
  have equal : (X.biUnion S).card = X.card + (X.biUnion Q).card := by omega
  have eq := singleton_tight S Q X (fun U _ => contract U) equal (mem_insert_self i T)
  omega

end Green51CircuitBoundary
#print axioms Green51CircuitBoundary.cover_even
#print axioms Green51CircuitBoundary.rows_at_most_two
#print axioms Green51CircuitBoundary.tight_subfamily
#print axioms Green51CircuitBoundary.singleton_tight
#print axioms Green51CircuitBoundary.pair_label
