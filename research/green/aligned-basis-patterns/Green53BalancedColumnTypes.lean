import Green53ParityThresholds
import Mathlib.Data.Nat.Choose.Sum

/-! # Balanced multiplicities for the distinct column types -/

open scoped Pointwise

namespace Green53AlignedBallPatterns
open Finset Green53Threshold
open scoped Classical
abbrev F := ZMod 2

def column {J : Type*} {m : ℕ} (c : Fin m → J → F) (j : J) : Fin m → F := fun i => c i j

noncomputable def block {J : Type*} [Fintype J] {m : ℕ}
    (c : Fin m → J → F) (t : Fin m → F) : Finset J :=
  univ.filter fun j => column c j = t

theorem central_cost (n : ℕ) : 2^n ≤ (n+1)*n.choose (n/2) := by
  rw [←Nat.sum_range_choose]
  calc
    _ ≤ ∑ _j ∈ range (n+1), n.choose (n/2) := sum_le_sum fun j _ => Nat.choose_le_middle j n
    _ = _ := by simp

/-- Choose one central layer in each type. Every row has discrepancy at most the
number of rows, and either choice of central layer has equal multiplicity. -/
theorem quotas {m : ℕ} (s : (Fin m → F) → ℕ) :
    ∃ k : (Fin m → F) → ℕ,
      (∀ t, k t ≤ s t ∧ (s t).choose (k t)=(s t).choose (s t/2)) ∧
      ∀ i, |∑ t, spin (t i) * ((s t:ℝ)-2*(k t:ℝ))| ≤ m := by
  classical
  let A : Matrix (Fin m) (Fin m → F) ℝ := fun i t => spin (t i)*(s t%2:ℕ)
  have bd (i : Fin m) (t : Fin m → F) : |A i t| ≤ 1 := by
    have u : s t%2=0 ∨ s t%2=1 := by omega
    rcases u with h|h <;> by_cases a : t i=0 <;> simp [A,spin,h,a]
  obtain ⟨e,sgn,bal⟩ := sign_balance A (fun _ => 1) (by simp) bd
  let k (t : Fin m → F) := if e t=1 then s t/2 else s t-s t/2
  refine ⟨k,?_,?_⟩
  · intro t
    by_cases h : e t=1
    · simp [k,h,Nat.div_le_self]
    · simp [k,h,Nat.choose_symm (Nat.div_le_self (s t) 2)]
  · intro i
    have id (t : Fin m → F) : ((s t:ℝ)-2*(k t:ℝ)) = (s t%2:ℕ)*e t := by
      have a := Nat.mod_add_div (s t) 2
      have b : ((s t%2:ℕ):ℝ) + 2*((s t/2:ℕ):ℝ) = (s t:ℝ) := by exact_mod_cast a
      rcases sgn t with plus|minus
      · simp [k,plus]; linarith
      · have ne : e t≠1 := by rw [minus]; norm_num
        simp only [k,if_neg ne,Nat.cast_sub (Nat.div_le_self _ _),minus,mul_neg_one]
        linarith
    simpa only [id, A, mul_assoc, mul_one] using bal i
end Green53AlignedBallPatterns

#print axioms Green53AlignedBallPatterns.F
#print axioms Green53AlignedBallPatterns.column
#print axioms Green53AlignedBallPatterns.block
#print axioms Green53AlignedBallPatterns.central_cost
#print axioms Green53AlignedBallPatterns.quotas
