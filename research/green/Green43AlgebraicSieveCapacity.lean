import Green43AlgebraicPrimeCharges
import Green43AlgebraicResidueColumns

/-! # Polynomial height and the number of integers in the canonical sieved set -/

namespace Green43AlgebraicSieveCapacity

open Finset Polynomial Green43 Green43AlgebraicPrimeCharges Green43AlgebraicResidueColumns
open scoped Classical

/-- Double count logarithmic prime weights, allowing the integer set and the prime set to be arbitrary. -/
theorem transpose (U : Finset ℤ) (S : Finset ℕ) (a : ℕ → ℤ) :
    ∑ p ∈ S, ((U.filter fun n => (p : ℤ) ∣ n - a p).card : ℝ) * Real.log p =
      ∑ n ∈ U, ∑ p ∈ hits S a n, Real.log p := by
  classical
  simp only [hits, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [← sum_filter]
  simp

/-- A finite certificate for any selection of fitting primes in the host window.
The polynomial and the selected primes may depend on the interval and all assigned residues. -/
theorem capacity (N : ℕ) (a : ℕ → ℤ) (lo hi : ℝ) (F : ℤ[X]) (nz : F ≠ 0)
    (S : Finset ℕ) (within : ∀ p ∈ S, p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) < hi)
    (fit : ∀ p ∈ S, (p : ℤ) ∣ F.eval (a p))
    {L : ℝ} (hL : 0 ≤ L) (height : ∀ n ∈ Icc (1 : ℤ) N, F.eval n ≠ 0 →
      Real.log (F.eval n).natAbs ≤ L) :
    ∑ p ∈ S, ((N : ℝ) / p - 1 - F.natDegree) * Real.log p ≤
      sievedCard N a lo hi * L := by
  classical
  let I := Icc (1 : ℤ) N
  let E := I.filter fun n => F.eval n = 0
  let U := (sievedSet N a lo hi).filter fun n => F.eval n ≠ 0
  have ecard : E.card ≤ F.natDegree := root_count F nz I
  have sub (p : ℕ) (hp : p ∈ S) :
      column N p (a p) \ E ⊆ U.filter fun n => (p : ℤ) ∣ n - a p := by
    intro n hn
    obtain ⟨hc, he⟩ := mem_sdiff.mp hn
    obtain ⟨hi',hres⟩ := mem_filter.mp hc
    have hnz : F.eval n ≠ 0 := fun h => he (mem_filter.mpr ⟨hi',h⟩)
    have ⟨pp,pl,ph⟩ := within p hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hi',p,pp,pl,ph,hres⟩,hnz⟩,hres⟩
  calc
    _ ≤ ∑ p ∈ S, ((U.filter fun n => (p : ℤ) ∣ n - a p).card : ℝ) * Real.log p := by
      apply sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast (within p hp).1.one_le))
      have c := card_le_card_sdiff_add_card (s := column N p (a p)) (t := E)
      have b := card_le_card (sub p hp)
      have h : (column N p (a p)).card ≤ (U.filter fun n => (p : ℤ) ∣ n - a p).card + F.natDegree := by omega
      have h' : ((column N p (a p)).card : ℝ) ≤ ((U.filter fun n => (p : ℤ) ∣ n - a p).card : ℝ) + F.natDegree := by exact_mod_cast h
      linarith [column_count N p (within p hp).1.pos (a p)]
    _ = _ := transpose U S a
    _ ≤ ∑ _n ∈ U, L := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hs,ne⟩ := mem_filter.mp hn
      exact (log_charge F S a (fun p hp => (within p hp).1) fit ne).trans (height n (mem_filter.mp hs).1 ne)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hL
      exact_mod_cast card_filter_le (sievedSet N a lo hi) (fun n => F.eval n ≠ 0)

end Green43AlgebraicSieveCapacity

#print axioms Green43AlgebraicSieveCapacity.transpose
#print axioms Green43AlgebraicSieveCapacity.capacity
