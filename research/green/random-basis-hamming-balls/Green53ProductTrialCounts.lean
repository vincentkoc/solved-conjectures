import Mathlib

/-! # Finite counting for a trial with one coordinate left free -/

open scoped Pointwise

open Finset
namespace Green53BasisHoles

variable {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y]

theorem split_trial_count (i : I) (A : (I → Y) → Prop) [DecidablePred A] :
    (univ.filter A).card = ∑ z : {j : I // j ≠ i} → Y,
      (univ.filter fun v : Y => A ((Equiv.funSplitAt i Y).symm (v,z))).card := by
  classical
  let e := Equiv.funSplitAt i Y
  calc
    _ = ∑ x : I → Y, if A x then 1 else 0 := by simp [←sum_filter]
    _ = ∑ p : Y × ({j : I // j ≠ i} → Y), if A (e.symm p) then 1 else 0 := by
      apply Fintype.sum_equiv e
      intro x
      simp
    _ = _ := by rw [Fintype.sum_prod_type,sum_comm]; simp [←sum_filter,e]

theorem slice_bound (i : I) (A : (I → Y) → Prop) [DecidablePred A] (den : ℕ)
    (h : ∀ z : {j : I // j ≠ i} → Y,
      (univ.filter fun v : Y => A ((Equiv.funSplitAt i Y).symm (v,z))).card * den ≤ Fintype.card Y) :
    (univ.filter A).card * den ≤ Fintype.card (I → Y) := by
  classical
  rw [split_trial_count i A,sum_mul]
  calc
    _ ≤ ∑ _z : {j : I // j ≠ i} → Y, Fintype.card Y := sum_le_sum (fun z _ => h z)
    _ = _ := by
      have eqn := Fintype.card_congr (Equiv.funSplitAt i Y)
      simpa [Fintype.card_prod,Nat.mul_comm] using eqn.symm

end Green53BasisHoles

#print axioms Green53BasisHoles.split_trial_count
#print axioms Green53BasisHoles.slice_bound
