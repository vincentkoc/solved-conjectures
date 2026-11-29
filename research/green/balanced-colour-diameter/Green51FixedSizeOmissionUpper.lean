import Green51UniformOmissionSteps
import Green51FixedSizeOmissionLower

/-! # A uniform finite upper bound at the missing-direction threshold -/

open scoped Pointwise

open Finset Real Green51PartitionFailure
open scoped Classical Pointwise
namespace Green51BalancedOmissions
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V] [Fintype V]

theorem fixed_size_upper (A T : Finset V) (nz : 0∉T) {k : ℕ} (room : (T.card+1)*k < A.card) :
    let r : ℝ := T.card
    let a : ℝ := A.card
    let N : ℝ := Fintype.card V
    let D := a-(r+1)*k
    omission_rate A T k ≤ exp (-(r*((k:ℝ)*((k:ℝ)-1)-2)/(2*N))+
      k*collision_allowance N a r k D) := by
  intro r a N D
  let W := collision_allowance N a r k D
  have rk : 0 ≤ r := Nat.cast_nonneg _
  have ka : k<A.card := (Nat.le_mul_of_pos_left k (Nat.succ_pos T.card)).trans_lt room
  have ar : a ≤ N := by dsimp only [a,N];exact_mod_cast card_le_univ A
  have np : 0<N := (show 0<a by dsimp only [a];exact_mod_cast (show 0<A.card by omega)).trans_le ar
  have dp : 0<D := by dsimp [D,a,r];apply sub_pos.mpr;exact_mod_cast room
  have wp : 0 ≤ W := by dsimp only [W,collision_allowance];have : 0≤N-a := sub_nonneg.mpr ar;positivity
  let f (j : ℕ) := -(r*((j:ℝ)*((j:ℝ)-1)-2)/(2*N))+j*W
  have tiny (j : ℕ) (hj : j≤2) : 0≤f j := by
    have cmp : (j:ℝ)*((j:ℝ)-1)-2 ≤ 0 := by interval_cases j <;> norm_num
    dsimp only [f]
    exact add_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos rk cmp)
      (by positivity))) (mul_nonneg (Nat.cast_nonneg _) wp)
  have all (j : ℕ) (hj : j≤k) : omission_rate A T j ≤ exp (f j) := by
    induction j with
    | zero => rw [omission_zero];exact one_le_exp (tiny 0 (by decide))
    | succ j ih =>
      by_cases h : 2≤j
      · have jk : j≤k := by omega
        have step := avoidance_upper_step A T nz room h jk
        calc _ ≤ omission_rate A T j * exp (-r*j/N+W) := step
             _ ≤ exp (f j)*exp (-r*j/N+W) := mul_le_mul_of_nonneg_right (ih jk) (exp_pos _).le
             _ = exp (f (j+1)) := by rw [←exp_add];congr 1;dsimp [f];push_cast;ring
      · exact (omission_at_most_one A T (hj.trans ka.le)).trans (one_le_exp (tiny (j+1) (by omega)))
  exact all k le_rfl

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.fixed_size_upper
