import CunninghamJonesUnconditionalQuadratics
import CunninghamJonesExceptionalShiftPair
import CunninghamJonesCoincidentQuadratics

/-! The first exponent is the sole dependent odd specialization of the pair t,t+6. -/
namespace CunninghamChain.JonesQuadraticShifts
open Polynomial Finset JonesJointFields
open scoped Classical
noncomputable section

theorem pair_nonsquare {u : ℕ} (pos : 0 < u) (good : u ≠ 2) :
    ¬ IsSquare (discrValue u 0*discrValue u 3) := by
  have num : discrValue u 0*discrValue u 3=(((8*u+5)*(512*u+5):ℕ):ℚ)/9 := by
    push_cast
    norm_num [discrValue]
    ring
  rintro ⟨y,hy⟩
  have sq : IsSquare (((8*u+5)*(512*u+5):ℕ):ℚ) := by
    rw [num] at hy
    refine ⟨3*y,?_⟩
    linear_combination 9*hy
  exact ((first_seventh_square u).mp (Rat.isSquare_natCast_iff.mp sq)).elim pos.ne' good

theorem pair_degree_four {u : ℕ} (pos : 0 < u) (good : u ≠ 2) :
    Module.finrank ℚ ((monicQuad (coefficient u 0))*(monicQuad (coefficient u 3))).SplittingField=4 := by
  let A : Finset ℕ := {0,3}
  have single (a : ℕ) : ¬ IsSquare (discrValue u a) := fun h => (not_lt_of_ge h.nonneg)
    (mul_neg_of_neg_of_pos (by norm_num : (-1/3:ℚ)<0) (by positivity))
  have banks : A.powerset = {∅,{0},{3},{0,3}} := by decide
  have indep : ∀ B ⊆ A, B.Nonempty → ¬ IsSquare (∏ a ∈ B,discrValue u a) := by
    intro B sub ne
    have belongs := Finset.mem_powerset.mpr sub
    rw [banks] at belongs
    simp only [Finset.mem_insert, Finset.mem_singleton] at belongs
    rcases belongs with rfl|rfl|rfl|rfl
    · exact (Finset.not_nonempty_empty ne).elim
    · simpa only [Finset.prod_singleton] using single 0
    · simpa only [Finset.prod_singleton] using single 3
    · simpa using pair_nonsquare pos good
  have pd : (∏ a ∈ A,monicQuad (coefficient u a))=monicQuad (coefficient u 0)*monicQuad (coefficient u 3) := by simp [A]
  exact (congrArg (fun g : ℚ[X] => Module.finrank ℚ g.SplittingField) pd).symm.trans
    ((at_integral_parameter u A indep).trans (by decide))

theorem exact_shift_six_degree {t : ℕ} (odd : Odd t) :
    Module.finrank ℚ ((shiftedJones 2 t 0)*(shiftedJones 2 t 3)).SplittingField=if t=1 then 2 else 4 := by
  split_ifs with eq
  · subst t
    have pol : shiftedJones 2 1 0*shiftedJones 2 1 3=firstQuadratic*seventhQuadratic :=
      congrArg₂ (·*·) two_shifted_quadratics.1 two_shifted_quadratics.2
    exact (congrArg (fun g : ℚ[X] => Module.finrank ℚ g.SplittingField) pol).trans first_seventh_common_degree
  · have good : (2:ℕ)^t≠2 := fun h => eq ((pow_right_injective₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ)≠1))
      (show (2:ℕ)^t=2^1 by simpa using h))
    have pol := congrArg₂ (·*·) (shifted_quadratic odd 0) (shifted_quadratic odd 3)
    exact (congrArg (fun g : ℚ[X] => Module.finrank ℚ g.SplittingField) pol).trans
      (pair_degree_four (pow_pos (by decide) _) good)

#print axioms pair_degree_four
#print axioms exact_shift_six_degree
end
end CunninghamChain.JonesQuadraticShifts
