import CunninghamJonesCubicGenerator
import CunninghamJonesCubicWindows
import CunninghamJonesFourthOrderSmallCutoffs

/-! Exact parameter and cutoff exceptions at shifted Carmichael gcd four. -/
namespace CunninghamChain.JonesShiftedFour
open JonesCubicCurve
noncomputable section

private theorem cubic_test {t : ℕ} (input : t<2^20 ∨ generatorComplete) :
    cubicParameter t ↔ t=3 :=
  input.elim (fun h => cubic_below_two_pow_twenty h) (fun gen => cubic_iff_three gen t)

private theorem raise_cutoff {B C m : ℕ} (h : boundedFourth B m) (le : B≤C) : boundedFourth C m := by
  obtain ⟨hm,j,hj,four,small,red⟩ := h
  exact ⟨hm,j,hj,four,small.trans le,red⟩

private theorem cutoff_pos {B m : ℕ} (h : boundedFourth B m) : 0<B := by
  obtain ⟨_,j,hj,_,small,_⟩ := h
  exact (Nat.gcd_pos_of_pos_left _ hj).trans_le small

private theorem first : boundedFourth 1 (jonesConstant 3) :=
  (cutoff_below_three (by decide) (by decide) _).mpr (by decide)

/-- All cutoffs through ten, including the empty cutoff zero. -/
theorem dyadic_cutoff_ten {t B : ℕ} (ht : 3≤t) (odd : Odd t) (hi : B≤10)
    (input : t<2^20 ∨ generatorComplete) : boundedFourth B (jonesConstant t) ↔ t=3 ∧ 0<B := by
  constructor
  · intro h
    have cubic := (cutoff_ten (B:=10) (by decide) (by decide)).mp (raise_cutoff h hi)
    exact ⟨(cubic_test input).mp ⟨ht,odd,cubic⟩,cutoff_pos h⟩
  · rintro ⟨rfl,pos⟩
    exact raise_cutoff first pos

/-- For arbitrary cutoffs the only violation of the order bound is t=3, B=1. -/
theorem dyadic_cap_exception {t B : ℕ} (ht : 3≤t) (odd : Odd t) (input : t<2^20 ∨ generatorComplete) :
    (boundedFourth B (jonesConstant t) ∧ (B+1)*(2*B-1)<t) ↔ t=3 ∧ B=1 := by
  constructor
  · rintro ⟨h,lt⟩
    have atThree : t=3 := by
      by_contra ne
      apply (not_le.mpr lt)
      apply dyadic_parameter_cap odd h
      intro u hu eq
      exact ne ((cubic_test input).mp ⟨ht,odd,u,hu,eq⟩)
    have pos := cutoff_pos h
    refine ⟨atThree,?_⟩
    by_contra ne
    have lb := Nat.mul_le_mul (show 3≤B+1 by omega) (show 1≤2*B-1 by omega)
    omega
  · rintro ⟨rfl,rfl⟩
    exact ⟨first,by decide⟩

#print axioms dyadic_cutoff_ten
#print axioms dyadic_cap_exception
end
end CunninghamChain.JonesShiftedFour
