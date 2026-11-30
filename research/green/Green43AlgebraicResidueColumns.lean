import FormalConjectures.GreensOpenProblems.«43»
import Mathlib.Data.Int.CardIntervalMod

/-! # A residue column in the interval of the canonical sieve -/

namespace Green43AlgebraicResidueColumns

open Finset
open scoped Classical

def column (N p : ℕ) (c : ℤ) : Finset ℤ :=
  (Icc (1 : ℤ) N).filter fun n => (p : ℤ) ∣ n - c

theorem column_bounds (N p : ℕ) (hp : 0 < p) (c : ℤ) :
    (N : ℝ) / p - 1 ≤ (column N p c).card ∧ ((column N p c).card : ℝ) ≤ N/p + 1 := by
  have eq : column N p c = (Ioc (0 : ℤ) N).filter fun n => n ≡ c [ZMOD (p : ℤ)] := by
    ext n
    simp only [column, mem_filter, mem_Icc, mem_Ioc]
    have e : n ≡ c [ZMOD (p : ℤ)] ↔ (p : ℤ) ∣ n - c := by
      rw [Int.modEq_comm, Int.modEq_iff_dvd]
    rw [e]
    omega
  have count := Int.Ioc_filter_modEq_card (0 : ℤ) (N : ℤ) (by exact_mod_cast hp : 0 < (p : ℤ)) c
  rw [← eq] at count
  let u : ℚ := ((N : ℚ) - (c : ℚ)) / (p : ℚ)
  let v : ℚ := (0 - (c : ℚ)) / (p : ℚ)
  have sub : u - v = (N : ℚ) / p := by dsimp [u,v]; ring
  have vu : v ≤ u := by linarith [show (0:ℚ) ≤ N / p by positivity]
  have f := Int.floor_mono vu
  have eqc : ((column N p c).card : ℤ) = ⌊u⌋ - ⌊v⌋ := by
    rw [count]
    simpa only [u, v, Int.cast_natCast, Int.cast_zero] using
      (max_eq_left (by omega : 0 ≤ ⌊u⌋ - ⌊v⌋))
  have eqc' : ((column N p c).card : ℚ) = (⌊u⌋ : ℤ) - (⌊v⌋ : ℤ) := by exact_mod_cast eqc
  have lower : (N : ℚ) / p - 1 ≤ ((column N p c).card : ℚ) := by
    linarith [Int.lt_floor_add_one u, Int.floor_le v]
  have upper : ((column N p c).card : ℚ) ≤ (N : ℚ) / p + 1 := by
    linarith [Int.floor_le u, Int.lt_floor_add_one v]
  have low : (((N : ℚ) / p - 1 : ℚ) : ℝ) ≤ (((column N p c).card : ℚ) : ℝ) := by exact_mod_cast lower
  have high : (((column N p c).card : ℚ) : ℝ) ≤ (((N : ℚ) / p + 1 : ℚ) : ℝ) := by exact_mod_cast upper
  simpa using And.intro low high

theorem column_count (N p : ℕ) (hp : 0 < p) (c : ℤ) :
    (N : ℝ) / p - 1 ≤ (column N p c).card := (column_bounds N p hp c).1

end Green43AlgebraicResidueColumns

#print axioms Green43AlgebraicResidueColumns.column
#print axioms Green43AlgebraicResidueColumns.column_bounds
#print axioms Green43AlgebraicResidueColumns.column_count
