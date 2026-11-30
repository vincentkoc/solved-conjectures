import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-! # Coordinate lower bounds in a uniform weak composition -/

open Finset
open scoped Classical

namespace Green39SpacingLowerBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- After subtracting the prescribed gaps, all remaining slack is freely distributed. -/
theorem translate (v : ι →₀ ℕ) (b : ℕ) :
    (((univ : Finset ι).finsuppAntidiag (b + ∑ i, v i)).filter (fun f => v ≤ f)).card =
      ((univ : Finset ι).finsuppAntidiag b).card := by
  classical
  symm
  have sum_add (a : ι →₀ ℕ) : (∑ i, (a+v) i) = (∑ i, a i) + ∑ i, v i := by
    simp only [Finsupp.add_apply, sum_add_distrib]
  apply card_bij (fun a _ => a+v)
  · intro a ha
    have sum_a := (mem_finsuppAntidiag.mp ha).1
    apply mem_filter.mpr
    exact ⟨mem_finsuppAntidiag.mpr ⟨(sum_add a).trans (by rw [sum_a]), subset_univ _⟩,
      fun i => by simp⟩
  · intro a ha a' ha' eq
    exact add_right_cancel eq
  · intro f hf
    obtain ⟨inside, le⟩ := mem_filter.mp hf
    have sum_f := (mem_finsuppAntidiag.mp inside).1
    let rem : ι →₀ ℕ := Finsupp.onFinset univ (fun i => f i-v i) (fun i _ => mem_univ i)
    have restore : rem+v=f := by
      ext i
      change f i-v i+v i=f i
      exact Nat.sub_add_cancel (le i)
    have sum_r := sum_add rem
    rw [restore, sum_f] at sum_r
    exact ⟨rem, mem_finsuppAntidiag.mpr ⟨(Nat.add_right_cancel sum_r).symm, subset_univ _⟩, restore⟩

theorem count (v : ι →₀ ℕ) (b : ℕ) :
    (((univ : Finset ι).finsuppAntidiag (b + ∑ i, v i)).filter (fun f => v ≤ f)).card =
      (Fintype.card ι+b-1).choose b := by
  rw [translate v b, card_finsuppAntidiag_nat_eq_choose]
  simp

#print axioms translate
#print axioms count

end Green39SpacingLowerBounds
