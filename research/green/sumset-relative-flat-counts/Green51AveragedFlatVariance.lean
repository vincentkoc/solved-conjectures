import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! # Second moments under transitive averaging -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset
open scoped Classical

theorem mean_contraction {G A : Type*} [Fintype G] [Fintype A] [Nonempty G] (T : A → ℝ)
    (v : G → A → ℝ) (M : ℝ) (mean : ∀ a,∑ g : G,v g a=(Fintype.card G:ℝ)*T a)
    (moments : ∀ g,∑ a : A,(v g a)^2 ≤ M) : ∑ a : A,(T a)^2 ≤ M := by
  let c := (Fintype.card G:ℝ)
  have pos : 0< c := by dsimp [c];exact_mod_cast Fintype.card_pos (α:=G)
  have each (a : A) : c*(T a)^2≤∑ g : G,(v g a)^2 := by
    have h : (∑ g : G,v g a)^2≤ c*∑ g : G,(v g a)^2 := by
      simpa only [card_univ] using (sq_sum_le_card_mul_sum_sq (s:=(univ : Finset G)) (f:=fun g => v g a))
    rw [mean] at h
    apply le_of_mul_le_mul_left _ pos
    change (c*T a)^2≤_ at h
    nlinarith only [h]
  have sm := sum_le_sum (s:=univ) fun a _ => each a
  rw [←mul_sum,sum_comm] at sm
  have bound := sum_le_sum (s:=univ) fun g _ => moments g
  apply le_of_mul_le_mul_left _ pos
  apply sm.trans
  simpa [c,nsmul_eq_mul] using bound

theorem centered_contraction {G A : Type*} [Fintype G] [Fintype A] [Nonempty G] (T : A → ℝ)
    (v : G → A → ℝ) (m V : ℝ) (mean : ∀ a,∑ g : G,v g a=(Fintype.card G:ℝ)*T a)
    (bound : ∀ g,∑ a : A,(v g a-m)^2≤ V) : ∑ a : A,(T a-m)^2≤ V := by
  apply mean_contraction (fun a => T a-m) (fun g a => v g a-m) V _ bound
  intro a
  rw [sum_sub_distrib,mean]
  simp [nsmul_eq_mul,mul_sub]

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.mean_contraction
#print axioms Green51AffineCountConcentration.centered_contraction
