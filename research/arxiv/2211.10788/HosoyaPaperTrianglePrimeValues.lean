import HosoyaPrimeInputRowIndex
import HosoyaPrimeFreePaperRows

/-! Section 5, question 2, reduced to a condition on the prime alone. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Nat

def paperTrianglePrimes : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ ∃ r : ℕ,rowHas r p}

theorem paper_triangle_primes_iff : paperTrianglePrimes ↔
    Set.Infinite {p : ℕ | p.Prime ∧ entryTest p} := by
  rw [paperTrianglePrimes,Set.infinite_iff_exists_gt,Set.infinite_iff_exists_gt]
  constructor
  · intro h B
    obtain ⟨p,⟨pp,mem⟩,lt⟩:=h (max 12 B)
    exact ⟨p,⟨pp,(all_rows_iff_test (by omega)).mp mem⟩,by omega⟩
  · intro h B
    obtain ⟨p,⟨pp,test⟩,lt⟩:=h (max 12 B)
    exact ⟨p,⟨pp,(all_rows_iff_test (by omega)).mpr test⟩,by omega⟩

#print axioms paper_triangle_primes_iff
end Arxiv.«2211.10788».DeterminantRows
