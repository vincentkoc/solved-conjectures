import Green51SparseAvoidanceFraction

/-! # An exponential lower bound for avoiding all prescribed directions -/

open scoped Pointwise

open Finset Real
open scoped Classical Pointwise
namespace Green51PartitionFailure
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]

theorem exp_neg_le_complement {x : ℝ} (lo : 0≤x) (hi : x≤1/2) : exp (-(2*x)) ≤ 1-x := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h : 1≤(1-x)*(2*x+1) := by nlinarith only [mul_nonneg lo (show 0≤1-2*x by linarith)]
  exact h.trans (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))

theorem avoid_exp (A T : Finset V) (nz : 0∉T) {m : ℕ} (hk : 0<A.card)
    (fits : 2*((T.card+1)*m) ≤ A.card) :
    exp (-2*(T.card+1:ℝ)*(m:ℝ)^2/A.card) ≤ (avoiding A T m).card/(A.card.choose m:ℝ) := by
  let x : ℝ := ((T.card:ℝ)+1)*m/A.card
  have pk : 0<(A.card:ℝ) := by exact_mod_cast hk
  have hi : x≤1/2 := by
    apply (div_le_iff₀ pk).mpr
    have h' : (2:ℝ)*(((T.card:ℝ)+1)*m) ≤ A.card := by exact_mod_cast fits
    linarith
  have base := exp_neg_le_complement (show 0≤x by dsimp [x];positivity) hi
  calc exp (-2*(T.card+1:ℝ)*(m:ℝ)^2/A.card) = exp ((m:ℝ)*(-(2*x))) := by
         congr 1;unfold x;ring
       _ = exp (-(2*x))^m := exp_nat_mul _ _
       _ ≤ (1-x)^m := pow_le_pow_left₀ (exp_pos _).le base _
       _ ≤ _ := avoid_fraction A T nz hk (by omega)

end Green51PartitionFailure

#print axioms Green51PartitionFailure.exp_neg_le_complement
#print axioms Green51PartitionFailure.avoid_exp
