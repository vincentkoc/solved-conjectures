import Erdos722InjectiveMatchCounts
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! A translate match uses at most one out of a binomial number of
labellings. The first bound keeps the size of the actual difference set. -/
namespace Erdos722.CyclicPacking
open Finset Equiv
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem match_times_choose_difference (A B : Finset X) (τ : Perm X)
    (long : LongCycles τ (A∩B).card) (size : A.card=B.card) :
    (labelHits A B τ).card*((Fintype.card X-(A\B).card).choose A.card)≤
      (Fintype.card X).factorial := by
  let N := Fintype.card X
  let l := A.card
  let h := (A\B).card
  have unionSize : h+l=(A∪B).card := by
    change (A\B).card+A.card=_
    rw [size,card_sdiff_add_card]
  have fits : h+l≤N := unionSize.symm ▸ card_le_univ (A∪B)
  have bin := Nat.choose_mul_factorial_mul_factorial (show l≤N-h by omega)
  have desc := Nat.factorial_mul_descFactorial (show h≤N by omega)
  have start := Nat.mul_le_mul_right ((N-h).choose l) (translate_injection_bound A B τ long size)
  refine start.trans_eq ?_
  change l.factorial*N.descFactorial h*(N-(A∪B).card).factorial*((N-h).choose l)=N.factorial
  rw [←unionSize,show N-(h+l)=N-h-l by omega]
  calc
    _=((N-h).choose l*l.factorial*(N-h-l).factorial)*N.descFactorial h := by ac_rfl
    _=_ := by rw [bin,desc]

theorem match_times_choose (A B : Finset X) (τ : Perm X)
    (long : LongCycles τ (A∩B).card) (size : A.card=B.card) :
    (labelHits A B τ).card*((Fintype.card X-A.card).choose A.card)≤
      (Fintype.card X).factorial := by
  have diff : (A\B).card≤A.card := card_le_card sdiff_subset
  have mono := Nat.choose_le_choose A.card (show Fintype.card X-A.card≤Fintype.card X-(A\B).card by omega)
  exact (Nat.mul_le_mul_left _ mono).trans (match_times_choose_difference A B τ long size)

#print axioms match_times_choose_difference
#print axioms match_times_choose
end
end Erdos722.CyclicPacking
