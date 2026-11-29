import Green51AvoidingSetGrowth

/-! # A lower bound for avoiding finitely many sums in a uniform fixed-size sample -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise
namespace Green51PartitionFailure
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]

theorem avoid_factorial (A T : Finset V) (nz : 0∉T) (m : ℕ) :
    (A.card-(T.card+1)*m)^m ≤ (avoiding A T m).card*m.factorial := by
  let s := A.card-(T.card+1)*m
  have induction_bound (j : ℕ) (hj : j≤ m) : s^j≤(avoiding A T j).card*j.factorial := by
    induction j with
    | zero =>
      simp [avoiding]
      exact ⟨∅,by simp⟩
    | succ j ih =>
      have small : s≤A.card-(T.card+1)*j := Nat.sub_le_sub_left
        (Nat.mul_le_mul_left _ (show j≤ m by omega)) _
      have step := avoiding_growth A T nz j
      calc s^(j+1) = s^j*s := pow_succ _ _
           _ ≤ ((avoiding A T j).card*j.factorial)*(A.card-(T.card+1)*j) :=
                 Nat.mul_le_mul (ih (by omega)) small
           _ = ((avoiding A T j).card*(A.card-(T.card+1)*j))*j.factorial := by ring
           _ ≤ ((avoiding A T (j+1)).card*(j+1))*j.factorial := Nat.mul_le_mul_right _ step
           _ = _ := by rw [Nat.factorial_succ];ring
  exact induction_bound _ le_rfl

theorem avoid_fraction (A T : Finset V) (nz : 0∉T) {m : ℕ} (hk : 0<A.card)
    (fits : (T.card+1)*m ≤ A.card) :
    (1-((T.card:ℝ)+1)*m/A.card)^m ≤ (avoiding A T m).card/(A.card.choose m:ℝ) := by
  have mk : m≤A.card := le_trans (Nat.le_mul_of_pos_left m (by omega : 0<T.card+1)) fits
  have pos : 0<(A.card:ℝ) := by exact_mod_cast hk
  have bin : 0<(A.card.choose m:ℝ) := by exact_mod_cast Nat.choose_pos mk
  have prodle : m.factorial*A.card.choose m≤A.card^m := by
    rw [←Nat.descFactorial_eq_factorial_mul_choose];exact Nat.descFactorial_le_pow _ _
  have count := avoid_factorial A T nz m
  have bound : (A.card-(T.card+1)*m)^m*A.card.choose m ≤ (avoiding A T m).card*A.card^m := calc
    _ ≤ (avoiding A T m).card*m.factorial*A.card.choose m := Nat.mul_le_mul_right _ count
    _ ≤ _ := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ prodle
  have hr : ((A.card:ℝ)-((T.card:ℝ)+1)*m)^m*(A.card.choose m:ℝ) ≤ (avoiding A T m).card*(A.card:ℝ)^m := by
    have h' := (Nat.cast_le (α:=ℝ)).mpr bound
    push_cast [Nat.cast_sub fits] at h'
    exact h'
  rw [show 1-((T.card:ℝ)+1)*m/A.card=((A.card:ℝ)-((T.card:ℝ)+1)*m)/A.card by field_simp,div_pow]
  apply (div_le_div_iff₀ (pow_pos pos _) bin).mpr
  exact hr

end Green51PartitionFailure

#print axioms Green51PartitionFailure.avoid_factorial
#print axioms Green51PartitionFailure.avoid_fraction
