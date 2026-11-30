import Erdos722OddTargetCensus

/-! Count disjoint translated pairs for every block size. The error includes all
nonidentity stabilizers, allowing even block size and groups with involutions. -/

namespace Erdos722.DenseRegularCollisions
open Finset Equiv OddRegularPoisson RegularPacking HigherRegularPacking
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem periodic_bound {k : ℕ} (room : 2*k ≤ Fintype.card G) :
    (periodicBlocks G k).card ≤ Fintype.card G * (Fintype.card G)^(k/2) := by
  let M := (univ : Finset G).erase 1
  have envelope : selfNumerator (Fintype.card G) k ≤ (Fintype.card G)^(k/2) := by
    unfold selfNumerator
    split
    · exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.div_le_self _ _) _)
    · exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_right Fintype.card_pos (by omega))
  calc
    _ ≤ ∑ a∈M, (fixedBlocks a k).card := card_biUnion_le
    _ ≤ ∑ _a∈M, (Fintype.card G)^(k/2) := sum_le_sum fun a ha =>
      (self_block_envelope a (mem_erase.mp ha).1 room).trans envelope
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
      exact Nat.mul_le_mul_right _ (card_le_univ _)

theorem target_census {k : ℕ} (room : 2*k ≤ Fintype.card G) :
    let v := Fintype.card G
    let K := v.choose k
    let T := (regularPairTargets G k).card
    T ≤ K*v ∧ K*v ≤ T + (K*k^2 + v^2*v^(k/2)) := by
  let v := Fintype.card G
  let K := (univ : Finset G).powersetCard k
  let B := periodicBlocks G k
  have kc : K.card = v.choose k := by simp [K,v]
  have each (A : Finset G) (h : A∈K) :
      v ≤ (disjointImages A).card + (k^2 + if A∈B then v else 0) := by
    by_cases bad : A∈B
    · rw [if_pos bad]
      omega
    · rw [if_neg bad, Nat.add_zero]
      exact free_disjoint_deficit (mem_powersetCard.mp h).2 bad
  have small : (∑ A∈K, if A∈B then v else 0) ≤ v*v^(k/2)*v := by
    rw [←sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
    exact Nat.mul_le_mul_right _ ((card_le_card (t:=B) (fun _ h => (mem_filter.mp h).2)).trans
      (periodic_bound room))
  change (regularPairTargets G k).card ≤ v.choose k*v ∧ v.choose k*v ≤ (regularPairTargets G k).card + _
  rw [target_row_count, ←kc]
  constructor
  · exact (sum_le_sum (s:=K) (fun A _ => disjoint_image_size A)).trans_eq (by simp [v])
  · have bound := sum_le_sum each
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, sum_add_distrib] at bound
    change K.card*v ≤ (∑ A∈K, (disjointImages A).card) + (K.card*k^2 + v^2*v^(k/2))
    exact bound.trans (Nat.add_le_add_left (Nat.add_le_add_left (small.trans_eq (by ring)) _) _)

#print axioms periodic_bound
#print axioms target_census
end
end Erdos722.DenseRegularCollisions
