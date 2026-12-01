import HosoyaPrimeRowDigitGrammar
import HosoyaPaperTrianglePrimeValues

/-! Complete interpretation of the digit grammar for the two questions about the entire triangle. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Nat

theorem digit_value_injective : Function.Injective zeckendorf := by
  intro p q h
  simpa using congrArg (fun l : List ℕ=>(l.map fib).sum) h

theorem row_iff_digits {r p : ℕ} (hr : 6 ≤ r) :
    rowHas r p ↔ p=fib (r-1) ∨ RowWord r p.zeckendorf := by
  constructor
  · intro h
    obtain ⟨a,d,rfl,rfl⟩:=row_half.mp h
    by_cases az : a=0
    · subst a;left;simp [boundary_cell]
    · exact Or.inr (interior_word a d (by omega) (by unfold halfRow;omega))
  · rintro (edge|word)
    · exact (row_iff_square hr).mpr (Or.inl edge)
    · obtain ⟨a,d,_,rfl,w⟩:=word_has_cell word
      exact row_half.mpr ⟨a,d,rfl,digit_value_injective w⟩

def triangleWord (p : ℕ) : Prop :=
  (∃ b : ℕ,p.zeckendorf=[b]) ∨ RowWord (greatestFib p) p.zeckendorf

theorem all_rows_iff_digits {p : ℕ} (hp : 13 ≤ p) :
    (∃ r,rowHas r p) ↔ triangleWord p := by
  constructor
  · rintro ⟨r,h⟩
    have hr:=row_large hp h
    by_cases e : p=fib (greatestFib p)
    · left;refine ⟨greatestFib p,?_⟩
      conv_lhs => rw [e]
      exact single_digit (le_greatestFib.mpr (by change 1≤p;omega))
    · have row:=unique_row_of_large_value hp h
      rw [decodedRow,if_neg (Ne.symm e)] at row
      obtain edge|word:=(row_iff_digits hr).mp h
      · exfalso;apply e
        rw [edge,greatestFib_fib (by omega : r-1≠1)]
      · exact Or.inr (row ▸ word)
  · rintro (⟨b,w⟩|word)
    · have eq:=congrArg (fun l : List ℕ=>(l.map fib).sum) w
      simp only [sum_zeckendorf_fib,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at eq
      exact ⟨b+1,row_half.mpr ⟨0,b,by omega,by simpa [boundary_cell] using eq⟩⟩
    · have r : 6≤greatestFib p := le_greatestFib.mpr (by change 8≤p;omega)
      exact ⟨_,(row_iff_digits r).mpr (Or.inr word)⟩

theorem paper_triangle_primes_iff_words : paperTrianglePrimes ↔
    Set.Infinite {p : ℕ | p.Prime ∧ triangleWord p} := by
  rw [paperTrianglePrimes,Set.infinite_iff_exists_gt,Set.infinite_iff_exists_gt]
  constructor
  · intro h B
    obtain ⟨p,⟨pp,mem⟩,lt⟩:=h (max 12 B)
    exact ⟨p,⟨pp,(all_rows_iff_digits (by omega)).mp mem⟩,by omega⟩
  · intro h B
    obtain ⟨p,⟨pp,test⟩,lt⟩:=h (max 12 B)
    exact ⟨p,⟨pp,(all_rows_iff_digits (by omega)).mpr test⟩,by omega⟩

theorem prime_free_iff_words {r : ℕ} (hr : 6 ≤ r) : primeFreeRow r ↔
    ¬(fib (r-1)).Prime ∧ ∀ p : ℕ,p.Prime → ¬RowWord r p.zeckendorf := by
  constructor
  · intro free
    have no (p : ℕ) (pp : p.Prime) (m : rowHas r p) : False := by
      obtain ⟨k,lo,hi,rfl⟩:=m
      exact free k lo hi pp
    exact ⟨(prime_free_iff_gap hr).mp free |>.1,fun p pp w=>no p pp ((row_iff_digits hr).mpr (Or.inr w))⟩
  · rintro ⟨edge,words⟩ k lo hi pp
    have h : rowHas r (cell (k-1) (r-k)) := ⟨k,lo,hi,rfl⟩
    obtain eq|w:=(row_iff_digits hr).mp h
    · exact edge (eq ▸ pp)
    · exact words _ pp w

#print axioms paper_triangle_primes_iff_words
#print axioms prime_free_iff_words
end Arxiv.«2211.10788».DeterminantRows
