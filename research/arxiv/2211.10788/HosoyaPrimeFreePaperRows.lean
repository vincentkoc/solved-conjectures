import HosoyaPrimeRowSquareCriterion

/-! Question 3 in section 5 of Ching, Flórez, Luca, Mukherjee and Saunders. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Nat

def primeFreeRow (r : ℕ) : Prop :=
  ∀ k : ℕ,1≤k → k≤r → ¬(cell (k-1) (r-k)).Prime

def paperPrimeFree : Prop := Set.Infinite {r : ℕ | r%3≠1 ∧ primeFreeRow r}

theorem prime_free_iff_gap {r : ℕ} (hr : 6≤r) : primeFreeRow r ↔
    ¬(fib (r-1)).Prime ∧
    ∀ p : ℕ,p.Prime → fib r<p → p<fib (r+1) → ¬rowSquare r p := by
  constructor
  · intro free
    have no (p : ℕ) (pp : p.Prime) (m : rowHas r p) : False := by
      obtain ⟨k,lo,hi,rfl⟩:=m
      exact free k lo hi pp
    exact ⟨fun pp=>no _ pp ((row_iff_square hr).mpr (Or.inl rfl)),
      fun p pp lo hi sq=>no p pp ((row_iff_square hr).mpr (Or.inr ⟨lo,hi,sq⟩))⟩
  · rintro ⟨edge,inter⟩ k lo hi pp
    have h : rowHas r (cell (k-1) (r-k)) := ⟨k,lo,hi,rfl⟩
    obtain eq|⟨low,high,sq⟩:=(row_iff_square hr).mp h
    · exact edge (eq ▸ pp)
    · exact inter _ pp low high sq

theorem paper_prime_free_iff_gap : paperPrimeFree ↔
    ∀ B : ℕ,∃ r>B,r%3≠1 ∧ ¬(fib (r-1)).Prime ∧
      ∀ p : ℕ,p.Prime → fib r<p → p<fib (r+1) → ¬rowSquare r p := by
  rw [paperPrimeFree,Set.infinite_iff_exists_gt]
  constructor
  · intro h B
    obtain ⟨r,⟨cl,free⟩,gt⟩:=h (max 5 B)
    exact ⟨r,by omega,cl,(prime_free_iff_gap (by omega)).mp free⟩
  · intro h B
    obtain ⟨r,gt,cl,edge,inter⟩:=h (max 5 B)
    exact ⟨r,⟨cl,(prime_free_iff_gap (by omega)).mpr ⟨edge,inter⟩⟩,by omega⟩

#print axioms paper_prime_free_iff_gap
end Arxiv.«2211.10788».DeterminantRows
