import Green51ParitySupportMean
import Green51CircuitContraction

/-! # Bounding the union of circuit supports by all parity presentations -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical symmDiff
namespace Green51CircuitMatching
variable {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]

theorem bits_singleton (T : Finset ι) : bits (fun i => {i}) T = T := by
  induction T using Finset.induction with
  | empty => simp [bits]
  | insert i T hi ih =>
    rw [show bits (fun i => {i}) (insert i T) = {i} ∆ bits (fun i => {i}) T from fold_insert hi, ih]
    ext a
    by_cases h : a = i <;> simp [mem_symmDiff, h, hi]

/-- A pointwise bound for all subfamilies gives a bound for the union of the supports. -/
theorem union_bound (S : ι → Finset α) (Q : ι → Finset β) (T : Finset ι)
    (h : ∀ U ⊆ T, (bits S U).card ≤ U.card + (bits Q U).card) :
    (T.biUnion S).card ≤ T.card + (T.biUnion Q).card := by
  have total := sum_le_sum (s := T.powerset) (fun U hu => h U (mem_powerset.mp hu))
  have singleton := mean_support (fun i : ι => {i}) T
  have un : T.biUnion (fun i => {i}) = T := by ext i; simp
  simp only [bits_singleton, un] at singleton
  have compare : 2^T.card * (T.biUnion S).card ≤ 2^T.card * (T.card + (T.biUnion Q).card) := by
    rw [Nat.mul_add, ← mean_support S, ← mean_support Q, ← singleton]
    rw [sum_add_distrib] at total
    simpa only [Nat.mul_add] using Nat.mul_le_mul_left 2 total
  exact Nat.le_of_mul_le_mul_left compare (by positivity)

variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]
open Green51GirthFrame Green51CircuitContraction

theorem bits_sum (S : ι → Finset G) (T : Finset ι) :
    (∑ a ∈ bits S T, a) = ∑ i ∈ T, ∑ a ∈ S i, a := by
  classical
  induction T using Finset.induction with
  | empty => simp [bits]
  | insert i T hi ih =>
    rw [show bits S (insert i T) = S i ∆ bits S T from fold_insert hi, sum_insert hi, ← ih]
    exact Green51FourSpace.subset_sum_add id (S i) (bits S T)

omit [AddCommGroup G] [Module F G] in
theorem word_parity (S Q : ι → Finset G) (T : Finset ι)
    (odd : ∀ i ∈ T, Odd ((S i).card + (Q i).card)) :
    ((bits S T).card + (bits Q T).card) % 2 = T.card % 2 := by
  classical
  induction T using Finset.induction with
  | empty => simp [bits]
  | insert i T hi ih =>
    have par := odd i (mem_insert_self _ _)
    have old := ih (fun j hj => odd j (mem_insert_of_mem hj))
    rw [Nat.odd_iff] at par
    have s := (card_symmDiff_parts (S i) (bits S T)).2
    have q := (card_symmDiff_parts (Q i) (bits Q T)).2
    rw [show bits S (insert i T) = S i ∆ bits S T from fold_insert hi,
      show bits Q (insert i T) = Q i ∆ bits Q T from fold_insert hi, card_insert_of_notMem hi]
    omega

/-- Any collection of directions covers at most its own size plus its noncircuit coordinates. -/
theorem circuit_union {D C Z : Finset G} (m : ShortestOddCircuit D C) (zd : Z ⊆ D)
    (T : Finset ι) (v : ι → G) (S Q : ι → Finset G)
    (vd : ∀ i ∈ T, v i ∈ D) (sc : ∀ i ∈ T, S i ⊆ C) (qz : ∀ i ∈ T, Q i ⊆ Z)
    (odd : ∀ i ∈ T, Odd ((S i).card + (Q i).card))
    (rep : ∀ i ∈ T, (∑ a ∈ S i, a) + (∑ b ∈ Q i, b) = v i) :
    (T.biUnion S).card ≤ T.card + Z.card := by
  classical
  have ssub {U : Finset ι} (ut : U ⊆ T) : bits S U ⊆ C :=
    (bits_subset S U).trans (biUnion_subset.mpr (fun i hi => sc i (ut hi)))
  have qu {U : Finset ι} (ut : U ⊆ T) : U.biUnion Q ⊆ Z := biUnion_subset.mpr (fun i hi => qz i (ut hi))
  apply (le_trans · (Nat.add_le_add_left (card_le_card (qu (Subset.rfl : T ⊆ T))) T.card))
  apply union_bound
  intro U ut
  let xs := U.toList.map v ++ (bits Q U).toList
  have len : xs.length = U.card + (bits Q U).card := by simp [xs]
  have hsum : (∑ a ∈ bits S U, a) + (∑ b ∈ bits Q U, b) = ∑ i ∈ U, v i := by
    rw [bits_sum, bits_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => rep i (ut hi)
  have eq : (∑ a ∈ bits S U, a) = xs.sum := by
    dsimp only [xs]
    rw [List.sum_append, sum_toList, U.sum_map_toList v, ← hsum, add_assoc, ZModModule.add_self, add_zero]
  have par := word_parity S Q U (fun i hi => odd i (ut hi))
  rw [← len]
  apply contraction m (ssub ut) xs _ (by rw [len]; omega) eq
  intro z hz
  rcases List.mem_append.mp hz with hv|hq
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact vd i (ut (by simpa using hi))
  · exact zd (qu ut (bits_subset Q U (by simpa using hq)))

end Green51CircuitMatching
#print axioms Green51CircuitMatching.bits_singleton
#print axioms Green51CircuitMatching.union_bound
#print axioms Green51CircuitMatching.bits_sum
#print axioms Green51CircuitMatching.word_parity
#print axioms Green51CircuitMatching.circuit_union
