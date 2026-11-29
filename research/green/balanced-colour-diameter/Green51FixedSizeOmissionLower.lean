import Green51OmissionGrowthRatios
import Green51ExponentialExtensionCost

/-! # A fixed-size omission probability with its exact leading exponent -/

open scoped Pointwise

open Finset Real Green51PartitionFailure
open scoped Classical Pointwise
namespace Green51BalancedOmissions
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]

theorem fixed_size_lower (A T : Finset V) (nz : 0∉T) {k : ℕ} (room : (T.card+1)*k < A.card) :
    exp (-((T.card:ℝ)*k*((k:ℝ)-1)/(2*((A.card:ℝ)-((T.card:ℝ)+1)*k)))) ≤ omission_rate A T k := by
  let D : ℝ := (A.card:ℝ)-((T.card:ℝ)+1)*k
  have dp : 0 < D := by dsimp [D];apply sub_pos.mpr;exact_mod_cast room
  have all (j : ℕ) (hj : j ≤ k) :
      exp (-((T.card:ℝ)*j*((j:ℝ)-1)/(2*D))) ≤ omission_rate A T j := by
    induction j with
    | zero => simp [omission_zero]
    | succ j ih =>
      have jk : j ≤ k := by omega
      have smaller := Nat.mul_le_mul_left (T.card+1) jk
      have space : D ≤ (A.card:ℝ)-((T.card:ℝ)+1)*j := by
        dsimp [D];apply sub_le_sub_left;exact_mod_cast smaller
      have low := one_step_lower (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) T.card) dp space
      have step := extension_ratio A T nz (smaller.trans_lt room)
      have e : -((T.card:ℝ)*(j+1:ℕ)*((j+1:ℕ)-1:ℝ)/(2*D)) =
          -((T.card:ℝ)*j*((j:ℝ)-1)/(2*D))-((T.card:ℝ)*j/D) := by push_cast;ring
      rw [e,sub_eq_add_neg,exp_add]
      exact (mul_le_mul (ih jk) low (exp_pos _).le (by unfold omission_rate;positivity)).trans step
  exact all k le_rfl

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.fixed_size_lower
