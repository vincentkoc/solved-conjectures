import HosoyaPrimeRowSquareCriterion
import Mathlib.Data.Nat.Fib.Zeckendorf

/-! Recover the unique possible row from a proposed value before testing primality. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Nat

def decodedRow (p : ℕ) : ℕ :=
  if fib (greatestFib p)=p then greatestFib p+1 else greatestFib p

def entryTest (p : ℕ) : Prop := p=fib (greatestFib p) ∨ rowSquare (greatestFib p) p

theorem row_large {r p : ℕ} (hp : 13≤p) (h : rowHas r p) : 6≤r := by
  by_contra! small
  obtain ⟨k,lo,hi,rfl⟩:=h
  interval_cases r <;> interval_cases k <;> norm_num [cell,Nat.fib] at hp

theorem unique_row_of_large_value {r p : ℕ} (hp : 13≤p) (h : rowHas r p) :
    r=decodedRow p := by
  have hr:=row_large hp h
  obtain e|⟨lo,hi,_⟩:=(row_iff_square hr).mp h
  · rw [e,decodedRow,greatestFib_fib (by omega : r-1≠1),if_pos rfl]
    omega
  · have b : greatestFib p=r := by
      have low:=le_greatestFib.mpr lo.le
      have high:=greatestFib_lt.mpr hi
      omega
    rw [decodedRow,b,if_neg (Nat.ne_of_lt lo)]

theorem all_rows_iff_test {p : ℕ} (hp : 13≤p) :
    (∃ r,rowHas r p) ↔ entryTest p := by
  have hb : 7≤greatestFib p := le_greatestFib.mpr (by simpa [Nat.fib] using hp)
  have low:=fib_greatestFib_le p
  have high:=lt_fib_greatestFib_add_one p
  by_cases e : p=fib (greatestFib p)
  · refine ⟨fun _=>Or.inl e,fun _=>?_⟩
    exact ⟨greatestFib p+1,(row_iff_square (by omega)).mpr (Or.inl (by simpa using e))⟩
  · constructor
    · rintro ⟨r,h⟩
      have row:=unique_row_of_large_value hp h
      rw [decodedRow,if_neg (Ne.symm e)] at row
      subst r
      rcases (row_iff_square (by omega)).mp h with edge|inter
      · have lt:=fib_lt_fib_succ (show 2≤greatestFib p-1 by omega)
        rw [show greatestFib p-1+1=greatestFib p by omega] at lt
        omega
      · exact Or.inr inter.2.2
    · rintro (no|sq)
      · exact (e no).elim
      · exact ⟨_,(row_iff_square (by omega : 6≤greatestFib p)).mpr
          (Or.inr ⟨lt_of_le_of_ne low (Ne.symm e),high,sq⟩)⟩

#print axioms all_rows_iff_test
#print axioms unique_row_of_large_value
end Arxiv.«2211.10788».DeterminantRows
