import Green51DenseCircuitTranslations

/-! # Relations and direction cosets of dense circuit translates -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise symmDiff
namespace Green51CircuitContraction
open Green51GirthFrame
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

/-- Every vector in the circuit span has a subset representation of either parity. -/
theorem parity_lift {D C : Finset G} (m : ShortestOddCircuit D C) {z : G}
    (hz : z ∈ Submodule.span F (C : Set G)) (n : ℕ) :
    ∃ S ⊆ C, S.card % 2 = n % 2 ∧ (∑ s ∈ S, s) = z := by
  obtain ⟨S, sc, sum⟩ := subset_sum C z hz
  by_cases h : S.card % 2 = n % 2
  · exact ⟨S, sc, h, sum⟩
  · have size := card_sdiff_add_card_eq_card sc
    have odd := m.2.1
    rw [Nat.odd_iff] at odd
    exact ⟨C \ S, sdiff_subset, by omega, (circuit_complement_sum sc m.2.2.1).trans sum⟩

/-- A short sum of dense translations in the circuit span vanishes. -/
theorem dense_relation {D C : Finset G} (m : ShortestOddCircuit D C) (ys : List G)
    (room : ∀ y ∈ ys, 3 * ys.length ≤ (choices D C y).card) (rel : ys.sum ∈ Submodule.span F (C : Set G)) :
    ys.sum = 0 := by
  obtain ⟨S, sc, par, z⟩ := parity_lift m rel 0
  have h := dense_contraction m sc ys [] (by simp) (by simpa using par)
    (by simpa using z) (by simpa using room)
  have zero : S = ∅ := card_eq_zero.mp (by simpa using h)
  simpa only [zero, sum_empty] using z.symm

/-- Directions in a coset reached by dense translations are translates of circuit elements. -/
theorem dense_coset {D C : Finset G} (m : ShortestOddCircuit D C) (ys : List G) {x : G} (hx : x ∈ D)
    (room : ∀ y ∈ ys, 3 * ys.length + 1 ≤ (choices D C y).card) (rel : x + ys.sum ∈ Submodule.span F (C : Set G)) :
    ∃ c ∈ C, x = ys.sum + c := by
  obtain ⟨S, sc, par, z⟩ := parity_lift m rel 1
  have h := dense_contraction m sc ys [x] (by simpa using hx) (by simpa using par)
    (by simpa only [List.sum_cons, List.sum_nil, add_zero, add_comm x ys.sum] using z) (by simpa using room)
  have size : S.card = 1 := by simp only [List.length_cons, List.length_nil, Nat.zero_add] at h; omega
  obtain ⟨c, rfl⟩ := card_eq_one.mp size
  refine ⟨c, sc (mem_singleton_self _), ?_⟩
  rw [sum_singleton] at z
  rw [z, add_left_comm, ZModModule.add_self, add_zero]

end Green51CircuitContraction
#print axioms Green51CircuitContraction.parity_lift
#print axioms Green51CircuitContraction.dense_relation
#print axioms Green51CircuitContraction.dense_coset
