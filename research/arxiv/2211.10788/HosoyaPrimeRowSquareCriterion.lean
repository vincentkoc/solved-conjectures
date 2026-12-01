import HosoyaPrimeRowSquareDecoder
import HosoyaPrimeRowDisplacementSize
import HosoyaPrimeRowPhysicalSquares

/-! Exact membership in a determinant Hosoya row by the Fibonacci gap and one square. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Nat

theorem same_parity_of_sign {d e : ℕ} (h : (-1:ℤ)^d=(-1:ℤ)^e) : d%2=e%2 := by
  have eq : Even d ↔ Even e := by
    rw [←neg_one_pow_eq_one_iff_even (by decide : (-1:ℤ)≠1),h,neg_one_pow_eq_one_iff_even (by decide : (-1:ℤ)≠1)]
  rw [Nat.even_iff,Nat.even_iff] at eq
  omega

theorem row_of_square {r p : ℕ} (hr : 6≤r) (lo : fib r<p) (hi : p<fib (r+1))
    (sq : rowSquare r p) : rowHas r p := by
  let D:=traceLucas (r+2)-5*(p:ℤ)
  obtain ⟨d,sign,par⟩:=square_displacement (D:=D) sq
  have size : 2*traceLucas d<2*traceLucas (r-1) := by
    have b:=gap_displacement hr lo hi
    change |D| < _ at b
    rcases sign with h|h <;> rw [h] at b
    · simpa [abs_of_pos (trace_positive d)] using b
    · simpa [abs_of_pos (trace_positive d)] using b
  have ld : d<r-1 := by
    by_contra! h
    have m:=trace_monotone_tail (show r-2≤d-1 by omega)
    dsimp at m
    rw [show r-2+1=r-1 by omega,show d-1+1=d by omega] at m
    omega
  let a:=(r-1-d)/2
  have same:=same_parity_of_sign par
  have rr : r=a+a+d+1 := by dsimp [a];omega
  let q:=cell a (a+d)
  have qc : traceLucas (r+2)-5*(q:ℤ)=2*(-1:ℤ)^a*traceLucas d := by
    rw [rr];dsimp [q];linear_combination -cell_trace a d
  have qs : traceLucas (r+2)-5*(q:ℤ)=2*traceLucas d ∨
      traceLucas (r+2)-5*(q:ℤ)= -(2*traceLucas d) := by
    rw [qc]
    rcases signs a with h|h <;> rw [h] <;> ring_nf <;> simp
  have congr : (5:ℤ)∣D-(traceLucas (r+2)-5*(q:ℤ)) :=
    ⟨(q:ℤ)-p,by dsimp [D];ring⟩
  have e:=same_signed_displacement (trace_prime_to_five d) congr sign qs
  apply row_half.mpr
  exact ⟨a,d,rr,by dsimp [D,q] at e;omega⟩

theorem row_iff_square {r p : ℕ} (hr : 6≤r) : rowHas r p ↔
    p=fib (r-1) ∨ (fib r<p ∧ p<fib (r+1) ∧ rowSquare r p) := by
  constructor
  · intro h
    obtain ⟨a,d,rfl,rfl⟩:=row_half.mp h
    cases a with
    | zero => left;simp [boundary_cell]
    | succ a =>
      right
      have gap:=interior_gap a (a+d) (by omega)
      rw [show a+(a+d)+3=a+1+(a+1)+d+1 by omega,show a+(a+d)+4=a+1+(a+1)+d+1+1 by omega,
        show a+d+1=a+1+d by omega] at gap
      exact ⟨gap.1,gap.2,row_square_of_cell ..⟩
  · rintro (rfl|⟨lo,hi,sq⟩)
    · exact row_half.mpr ⟨0,r-1,by omega,by simp [boundary_cell]⟩
    · exact row_of_square hr lo hi sq

#print axioms row_iff_square
end Arxiv.«2211.10788».DeterminantRows
