import Green51GirthColouring

/-! # The value of a marked circuit coordinate on an odd representation -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise
namespace Green51CircuitMatching
open Green51GirthFrame
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

/-- The marked functional reads the complement of the coordinate bit in every odd presentation. -/
theorem read_mark {D C H : Finset G} (m : ShortestOddCircuit D C) {p : G} (hp : p ∈ C)
    (bh : C.erase p ⊆ H) (ih : LinearIndepOn F id (H : Set G)) {i : G} (hi : i ∈ C.erase p) :
    ∃ f : G →ₗ[F] F, (∀ c ∈ C, f c = if c = i then 0 else 1) ∧
      ∀ (S Q : Finset G), S ⊆ C → Q ⊆ H \ (C.erase p) → Odd (S.card + Q.card) →
        f ((∑ s ∈ S, s) + (∑ q ∈ Q, q)) = if i ∈ S then 0 else 1 := by
  classical
  obtain ⟨f, fc, fz⟩ := coordinate_colour m hp bh ih hi
  have ic := (mem_erase.mp hi).2
  have even : ((C.erase i).card : F) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    have sz := card_erase_of_mem ic
    have o := m.2.1
    rw [Nat.odd_iff] at o
    change 2 ∣ (C.erase i).card
    omega
  have z : f i = 0 := by
    have total := congrArg f m.2.2.1
    rw [map_sum, map_zero, ← C.add_sum_erase f ic] at total
    rw [sum_eq_card_nsmul (fun a ha => fc a (mem_erase.mp ha).2 (mem_erase.mp ha).1)] at total
    simpa [nsmul_eq_mul, even] using total
  have values (c) (hc : c ∈ C) : f c = if c = i then 0 else 1 := by
    split_ifs with eq
    · simpa [eq] using z
    · exact fc c hc eq
  refine ⟨f, values, ?_⟩
  intro S Q sc qh odd
  have bit (a) (ha : a ∈ S) : f a = 1 + (if a = i then 1 else 0) := by
    rw [values a (sc ha)]; by_cases h : a = i <;> simp [h, ZModModule.add_self]
  have os : (((S.card + Q.card : ℕ) : F)) = 1 := by
    obtain ⟨k, eq⟩ := odd
    rw [eq]; push_cast; rw [show (2 : F) = 0 by decide, zero_mul, zero_add]
  rw [map_add, map_sum, map_sum, sum_congr rfl bit, sum_eq_card_nsmul (fun q hq => fz q (qh hq)),
    sum_add_distrib, Finset.sum_ite_eq', sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one,
    add_right_comm, ← Nat.cast_add, os]
  by_cases h : i ∈ S <;> simp [h, ZModModule.add_self]

end Green51CircuitMatching
#print axioms Green51CircuitMatching.read_mark
