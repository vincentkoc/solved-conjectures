import Green51DenseCircuitCosets

/-! # The span of a bounded set of dense circuit translations -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise symmDiff
namespace Green51CircuitContraction
open Green51GirthFrame
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

/-- Independent translations are unnecessary for the transversality and coset conclusions. -/
theorem dense_span {D C Y : Finset G} (m : ShortestOddCircuit D C)
    (room : ∀ y ∈ Y, 3 * Y.card + 1 ≤ (choices D C y).card) :
    Disjoint (Submodule.span F (Y : Set G)) (Submodule.span F (C : Set G)) ∧
      ∀ x ∈ D, x ∈ Submodule.span F (Y : Set G) ⊔ Submodule.span F (C : Set G) →
        ∃ u ∈ Submodule.span F (Y : Set G), ∃ c ∈ C, x = u + c := by
  classical
  have enough {T : Finset G} (sub : T ⊆ Y) (y : G) (hy : y ∈ T.toList) :
      3 * T.toList.length + 1 ≤ (choices D C y).card := by
    have := room y (sub (by simpa using hy))
    have card := card_le_card sub
    rw [length_toList]; omega
  constructor
  · rw [Submodule.disjoint_def]
    intro z yz cz
    obtain ⟨T, sub, eq⟩ := subset_sum Y z yz
    have sums : T.toList.sum = z := by simpa using eq
    have h := dense_relation m T.toList (fun y hy => (Nat.le_succ _).trans (enough sub y hy)) (sums ▸ cz)
    simpa [sums] using h
  · intro x hx h
    obtain ⟨u, uy, v, vc, eq⟩ := Submodule.mem_sup.mp h
    obtain ⟨T, sub, rep⟩ := subset_sum Y u uy
    have sums : T.toList.sum = u := by simpa using rep
    have inC : x + T.toList.sum ∈ Submodule.span F (C : Set G) := by
      rw [sums, ←eq, add_right_comm, ZModModule.add_self, zero_add]; exact vc
    obtain ⟨c, cc, model⟩ := dense_coset m T.toList hx (enough sub) inC
    exact ⟨u, uy, c, cc, sums ▸ model⟩

end Green51CircuitContraction
#print axioms Green51CircuitContraction.dense_span
