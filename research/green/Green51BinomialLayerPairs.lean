import Mathlib

/-! # The mass of two different binomial layers -/

open Finset
open scoped Classical Pointwise
namespace Green51HammingCapacity

/-- Increasing the lower index below the centre increases a binomial coefficient. -/
private theorem choose_toward {n i j : ℕ} (le : i ≤ j) (half : j ≤ n / 2) :
    n.choose i ≤ n.choose j := by
  induction le with
  | refl => rfl
  | step prev ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Two different layers together contain at most a central layer of the next cube. -/
theorem pair_layers (n i j : ℕ) (ne : i ≠ j) :
    n.choose i + n.choose j ≤ (n + 1).choose ((n + 1) / 2) := by
  let k := n / 2
  have hk : n=2 * k + n%2 := (Nat.div_add_mod n 2).symm
  by_cases odd : n%2=1
  · have dim : n=2 * k + 1 := by omega
    have mid : 2 * k + 1 - k=k + 1 := by omega
    have eq : n.choose (k + 1) = n.choose k := by
      rw [dim, ←mid, Nat.choose_symm (by omega)]
    have a := Nat.choose_le_middle i n
    have b := Nat.choose_le_middle j n
    rw [show (n + 1) / 2=k + 1 by omega, Nat.choose_succ_succ, eq]
    simpa only [show n / 2=k by omega] using Nat.add_le_add a b
  · have dim : n=2 * k := by omega
    by_cases kz : k=0
    · subst k
      have h : n=0 := by omega
      subst n
      rcases i with _|i <;> rcases j with _|j <;> first | exact (ne rfl).elim | simp [Nat.choose]
    have small (u : ℕ) (hu : u ≠ k) : n.choose u ≤ n.choose (k - 1) := by
      by_cases l : u < k
      · apply choose_toward (by omega) (by omega)
      by_cases inside : u ≤ n
      · rw [← Nat.choose_symm inside]
        apply choose_toward (by omega) (by omega)
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; omega
    have center (u : ℕ) : n.choose u ≤ n.choose k := by
      simpa only [show n / 2=k by omega] using Nat.choose_le_middle u n
    have shape : (n + 1).choose ((n + 1) / 2) = n.choose (k - 1) + n.choose k := by
      rw [show (n + 1) / 2 = (k - 1) + 1 by omega, Nat.choose_succ_succ, show (k - 1).succ=k by omega]
    rw [shape]
    by_cases h : i=k
    · have h' : j≠k := by omega
      exact (Nat.add_comm (n.choose i) (n.choose j)) ▸ Nat.add_le_add (small j h') (center i)
    · exact Nat.add_le_add (small i h) (center j)

/-- Averaging the two-layer bound works for any family of at least two distinct layers. -/
theorem several_layers (n : ℕ) (S : Finset ℕ) (two : 2 ≤ S.card) :
    2 * (∑ i ∈ S, n.choose i) ≤ S.card * (n + 1).choose ((n + 1) / 2) := by
  let B := (n + 1).choose ((n + 1) / 2)
  let mass := ∑ i ∈ S, n.choose i
  have per (i) (hi : i ∈ S) :
      (S.card - 1) * n.choose i + mass ≤ (S.card - 1) * B + n.choose i := by
    have h := sum_le_sum (s:=S.erase i) (fun j hj => pair_layers n i j (ne_of_mem_erase hj).symm)
    rw [sum_add_distrib, sum_const, sum_const, card_erase_of_mem hi] at h
    have eq := sum_erase_add S (fun j => n.choose j) hi
    change (S.card - 1) * n.choose i + (∑ j ∈ S, n.choose j) ≤ (S.card - 1) * (n + 1).choose ((n + 1) / 2) + n.choose i
    change (S.card - 1) * n.choose i + (∑ j ∈ S.erase i, n.choose j) ≤ (S.card - 1) * (n + 1).choose ((n + 1) / 2) at h
    rw [← eq]
    omega
  have h := sum_le_sum per
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h
  change (S.card - 1) * mass + S.card * mass ≤ S.card * ((S.card - 1) * B) + mass at h
  change 2 * mass ≤ S.card * B
  have cnt : S.card = S.card - 1 + 1 := by omega
  apply Nat.le_of_mul_le_mul_left (c:=S.card - 1) _ (by omega)
  calc
    (S.card - 1) * (2 * mass) ≤ S.card * ((S.card - 1) * B) := by
      nth_rw 2 [cnt] at h
      rw [Nat.add_mul, one_mul] at h
      nlinarith only [h]
    _ = (S.card - 1) * (S.card * B) := by ring

end Green51HammingCapacity

#print axioms Green51HammingCapacity.pair_layers
#print axioms Green51HammingCapacity.several_layers
