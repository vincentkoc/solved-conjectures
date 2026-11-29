import Green51FanoLinePacking

/-! # The largest admissible odd width -/

namespace Green51FanoLinePacking
def width (s : ℕ) : ℕ := 14*(s/3)+(if s%3=0 then 1 else if s%3=1 then 7 else 11)

theorem width_feasible (s : ℕ) : Feasible (2*s+1) (width s) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases small : s<3
    · interval_cases s
      · exact one
      · exact three
      · exact five
    · have prev := ih (s-3) (by omega)
      have step := add prev (add three three)
      have len : 2*(s-3)+1+(3+3) = 2*s+1 := by omega
      have modEq : (s-3)%3=s%3 := by omega
      have size : width (s-3)+(7+7)=width s := by unfold width;rw [modEq];omega
      rwa [len,size] at step

theorem width_optimal (s : ℕ) : Odd (width s) ∧ 3*width s ≤ 7*(2*s+1) ∧
    ∀ g:ℕ, Odd g → 3*g ≤ 7*(2*s+1) → g ≤ width s := by
  unfold width
  split_ifs <;> rw [Nat.odd_iff] <;> constructor <;> (first | omega | (constructor <;> (first | omega | (intro g od cap;rw [Nat.odd_iff] at od;omega))))
end Green51FanoLinePacking

#print axioms Green51FanoLinePacking.width
#print axioms Green51FanoLinePacking.width_feasible
#print axioms Green51FanoLinePacking.width_optimal
