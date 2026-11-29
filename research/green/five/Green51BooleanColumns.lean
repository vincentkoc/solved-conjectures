import Mathlib

/-! # Boolean columns of a finite truth table -/

namespace Green51BooleanTable
def column : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,i => if i=n then (2^(2^n)-1) <<< 2^n else
      (column n i % 2^(2^n)) ||| (column n i <<< 2^n)

theorem complete (n:ℕ) (bits:ℕ → Bool) : ∃ r<2^n,∀ i<n,(column n i).testBit r=bits i := by
  induction n with
  | zero => exact ⟨0,by decide,by omega⟩
  | succ n ih =>
    obtain ⟨r,lt,matchBit⟩ := ih
    cases top:bits n with
    | false =>
      refine ⟨r,by rw [pow_succ];omega,?_⟩
      intro i hi
      by_cases last:i=n
      · subst i
        simp [column,Nat.testBit_shiftLeft,not_le.mpr lt,top]
      · simp [column,last,Nat.testBit_shiftLeft,not_le.mpr lt,lt,matchBit i (by omega)]
    | true =>
      let s := 2^n+r
      have ge : 2^n ≤ s := by dsimp [s];omega
      have diff : s-2^n=r := by dsimp [s];omega
      refine ⟨s,by dsimp [s];rw [pow_succ];omega,?_⟩
      intro i hi
      by_cases last:i=n
      · subst i
        simp [column,Nat.testBit_shiftLeft,ge,diff,lt,top]
      · simp [column,last,Nat.testBit_shiftLeft,ge,diff,not_lt.mpr ge,matchBit i (by omega)]
end Green51BooleanTable

#print axioms Green51BooleanTable.column
#print axioms Green51BooleanTable.complete
