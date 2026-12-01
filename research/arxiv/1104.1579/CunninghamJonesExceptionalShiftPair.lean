import Mathlib

/-! Exact exceptional integral parameters for the quadratic shifts zero and three. -/
namespace CunninghamChain.JonesQuadraticShifts
open Finset

theorem first_seventh_square (u : ℕ) :
    IsSquare ((8*u+5)*(512*u+5)) ↔ u=0 ∨ u=2 := by
  constructor
  · rintro ⟨y,hy⟩
    have norm : (1024*u+325)^2=(16*y)^2+99225 := by nlinarith only [hy]
    have lt : 16*y < 1024*u+325 := by
      by_contra! cap
      have sq := Nat.pow_le_pow_left cap 2
      omega
    have close : 16*y ≤ 1024*u+324 := by omega
    have sq := Nat.pow_le_pow_left close 2
    have cap : u ≤ 48 := by nlinarith only [norm,sq]
    let k (n : ℕ) := 64*n+(if n≤1 then 17 else if n≤9 then 19 else 20)
    have small : ∀ n ∈ Finset.range 49, n=0 ∨ n=2 ∨
        ((k n)^2 < (8*n+5)*(512*n+5) ∧ (8*n+5)*(512*n+5) < (k n+1)^2) := by decide
    rcases small u (mem_range.mpr (by omega)) with h|h|⟨lo,hi⟩
    · exact Or.inl h
    · exact Or.inr h
    · rw [hy,←pow_two] at lo hi
      by_cases le : y≤k u
      · exact ((Nat.not_lt_of_ge (Nat.pow_le_pow_left le 2)) lo).elim
      · exact ((Nat.not_lt_of_ge (Nat.pow_le_pow_left (show k u+1≤y by omega) 2)) hi).elim
  · rintro (rfl|rfl)
    · exact ⟨5,rfl⟩
    · exact ⟨147,rfl⟩

#print axioms first_seventh_square
end CunninghamChain.JonesQuadraticShifts
