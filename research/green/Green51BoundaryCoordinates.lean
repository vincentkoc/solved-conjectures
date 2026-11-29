import Green51ReadCircuitCoordinates
import Green51CircuitUnionBudget

/-! # Reading every circuit coordinate -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical
namespace Green51CircuitBoundary
open Green51GirthFrame Green51CircuitMatching
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

theorem read_any {D C H : Finset G} (m : ShortestOddCircuit D C) {p : G} (hp : p ∈ C)
    (bh : C.erase p ⊆ H) (ih : LinearIndepOn F id (H : Set G)) {i : G} (hi : i ∈ C) :
    ∃ f : G →ₗ[F] F, (∀ c ∈ C, f c = if c = i then 0 else 1) ∧
      ∀ (S Q : Finset G), S ⊆ C → Q ⊆ H \ (C.erase p) → Odd (S.card + Q.card) →
        f ((∑ s ∈ S, s) + (∑ q ∈ Q, q)) = if i ∈ S then 0 else 1 := by
  classical
  by_cases ip : i = p
  · subst i
    obtain ⟨f, fh⟩ := extend_values ih (fun _ => (1 : F))
    have sumB : (∑ x ∈ C.erase p, x) = p := by
      have h := circuit_complement_sum (singleton_subset_iff.mpr hp) m.2.2.1
      simpa [sdiff_singleton_eq_erase] using h
    have even : ((C.erase p).card : F) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      have sz := card_erase_of_mem hp
      have o := m.2.1
      rw [Nat.odd_iff] at o
      change 2 ∣ (C.erase p).card
      omega
    have zero : f p = 0 := by
      rw [← sumB, map_sum, sum_eq_card_nsmul (fun a ha => fh a (bh ha))]
      simp [nsmul_eq_mul, even]
    have values (c) (hc : c ∈ C) : f c = if c = p then 0 else 1 := by
      split_ifs with cp
      · simpa [cp] using zero
      · exact fh c (bh (mem_erase.mpr ⟨cp, hc⟩))
    refine ⟨f, values, ?_⟩
    intro S Q sc qh odd
    have bit (a) (ha : a ∈ S) : f a = 1 + (if a = p then 1 else 0) := by
      rw [values a (sc ha)]; by_cases h : a = p <;> simp [h, ZModModule.add_self]
    have os : (((S.card + Q.card : ℕ) : F)) = 1 := by
      obtain ⟨k, eq⟩ := odd
      rw [eq]; push_cast; rw [show (2 : F) = 0 by decide, zero_mul, zero_add]
    rw [map_add, map_sum, map_sum, sum_congr rfl bit, sum_eq_card_nsmul (fun q hq => fh q (mem_sdiff.mp (qh hq)).1),
      sum_add_distrib, Finset.sum_ite_eq', sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one,
      add_right_comm, ← Nat.cast_add, os]
    by_cases h : p ∈ S <;> simp [h, ZModModule.add_self]

  · exact read_mark m hp bh ih (mem_erase.mpr ⟨ip, hi⟩)
end Green51CircuitBoundary

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical
namespace Green51CircuitBoundary
open Green51GirthFrame Green51CircuitMatching Green51CircuitContraction
variable {G ι : Type*} [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq ι]

theorem contract_family {D C Z : Finset G} (m : ShortestOddCircuit D C) (zd : Z ⊆ D)
    (v : ι → G) (S Q : ι → Finset G) (vd : ∀ i, v i ∈ D)
    (sc : ∀ i, S i ⊆ C) (qz : ∀ i, Q i ⊆ Z)
    (odd : ∀ i, Odd ((S i).card + (Q i).card))
    (rep : ∀ i, (∑ a ∈ S i, a) + (∑ b ∈ Q i, b) = v i) (U : Finset ι) :
    (bits S U).card ≤ U.card + (bits Q U).card := by
  classical
  have ssub : bits S U ⊆ C :=
    (bits_subset S U).trans (biUnion_subset.mpr (fun i _ => sc i))
  have qu : U.biUnion Q ⊆ Z := biUnion_subset.mpr (fun i _ => qz i)
  let xs := U.toList.map v ++ (bits Q U).toList
  have len : xs.length = U.card + (bits Q U).card := by simp [xs]
  have hsum : (∑ a ∈ bits S U, a) + (∑ b ∈ bits Q U, b) = ∑ i ∈ U, v i := by
    rw [bits_sum, bits_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => rep i
  have eq : (∑ a ∈ bits S U, a) = xs.sum := by
    dsimp only [xs]
    rw [List.sum_append, sum_toList, U.sum_map_toList v, ← hsum, add_assoc, ZModModule.add_self, add_zero]
  have par := word_parity S Q U (fun i hi => odd i)
  rw [← len]
  apply contraction m ssub xs _ (by rw [len]; omega) eq
  intro z hz
  rcases List.mem_append.mp hz with hv|hq
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact vd i
  · exact zd (qu (bits_subset Q U (by simpa using hq)))

end Green51CircuitBoundary
#print axioms Green51CircuitBoundary.read_any
#print axioms Green51CircuitBoundary.contract_family
