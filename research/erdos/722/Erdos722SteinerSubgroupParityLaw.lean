import Erdos722SubgroupParityWeights
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Total variation and leading constants of the binary subgroup counts -/

namespace Erdos722.SlopeLimit
open Filter Topology Real
noncomputable section

def totalWeight (d : ℕ) := ∑' z, weight d z

def parityConstant (e : ℕ) := ∑' z, limitWeight e z

theorem limitWeight_nonneg (e : ℕ) (z : Parts) : 0≤limitWeight e z :=
  ge_of_tendsto' (weight_pointwise e z) (fun _ => weight_nonneg _ _)

theorem limitWeight_envelope (e : ℕ) (z : Parts) : limitWeight e z≤envelope z := by
  apply le_of_tendsto (weight_pointwise e z)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact weight_envelope (by omega) z

theorem limitWeight_summable (e : ℕ) : Summable (limitWeight e) :=
  envelope_summable.of_nonneg_of_le (limitWeight_nonneg e) (limitWeight_envelope e)

theorem parityConstant_pos (e : ℕ) : 0<parityConstant e := by
  let z : Parts := (0,0,e%2,0,0)
  have term : 0<limitWeight e z := by
    simp only [limitWeight,z,add_zero,Nat.mod_mod,true_and,if_true]
    exact div_pos (powTwo_pos _) (mul_pos (mul_pos (phi_bounds _).1 (phi_bounds _).1) (phi_bounds _).1)
  exact term.trans_le ((limitWeight_summable e).le_tsum z (fun j _ => limitWeight_nonneg e j))

/-- The parity constant is the leading coefficient of the labelled subgroup count
at scale 2 to the power 3d²/4. -/
theorem totalWeight_limit (e : ℕ) : Tendsto (fun n : ℕ => totalWeight (2*n+e)) atTop (𝓝 (parityConstant e)) := by
  apply tendsto_tsum_of_dominated_convergence envelope_summable (weight_pointwise e)
  filter_upwards [eventually_ge_atTop 1] with n hn z
  rw [Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _ _)]
  exact weight_envelope (by omega) z

theorem mass_difference_limit (e : ℕ) :
    Tendsto (fun n : ℕ => ∑' z, |weight (2*n+e) z-limitWeight e z|) atTop (𝓝 0) := by
  have summable := envelope_summable.mul_left 2
  have term (z : Parts) : Tendsto (fun n : ℕ => |weight (2*n+e) z-limitWeight e z|) atTop (𝓝 0) := by
    simpa using ((weight_pointwise e z).sub_const (limitWeight e z)).abs
  have dom : ∀ᶠ n : ℕ in atTop, ∀ z : Parts, ‖|weight (2*n+e) z-limitWeight e z|‖≤2*envelope z := by
    filter_upwards [eventually_ge_atTop 1] with n hn z
    rw [Real.norm_eq_abs,abs_abs]
    have h := abs_sub (weight (2*n+e) z) (limitWeight e z)
    rw [abs_of_nonneg (weight_nonneg _ _),abs_of_nonneg (limitWeight_nonneg _ _)] at h
    linarith [weight_envelope (d:=2*n+e) (by omega) z,limitWeight_envelope e z]
  simpa using tendsto_tsum_of_dominated_convergence summable term dom

def subgroupLaw (d : ℕ) (z : Parts) := weight d z/totalWeight d

def parityLaw (e : ℕ) (z : Parts) := limitWeight e z/parityConstant e

/-- Convergence in total variation; the displayed sum is twice the usual
total variation distance between the two probability mass functions. -/
theorem subgroupLaw_limit (e : ℕ) :
    Tendsto (fun n : ℕ => ∑' z, |subgroupLaw (2*n+e) z-parityLaw e z|) atTop (𝓝 0) := by
  let Z := parityConstant e
  have pos : 0<Z := parityConstant_pos e
  have half : 0<Z/2 := by linarith
  have small : ∀ᶠ n : ℕ in atTop, Z/2<totalWeight (2*n+e) :=
    (totalWeight_limit e).eventually_const_lt (by change Z/2<Z;linarith)
  have term (z : Parts) : Tendsto (fun n : ℕ => |subgroupLaw (2*n+e) z-parityLaw e z|) atTop (𝓝 0) := by
    have h := (weight_pointwise e z).div (totalWeight_limit e) pos.ne'
    simpa [subgroupLaw,parityLaw] using (h.sub_const (parityLaw e z)).abs
  have dom : ∀ᶠ n : ℕ in atTop, ∀ z : Parts, ‖|subgroupLaw (2*n+e) z-parityLaw e z|‖≤(3/Z)*envelope z := by
    filter_upwards [small,eventually_ge_atTop 1] with n bound hn z
    let d := 2*n+e
    have tot : 0<totalWeight d := half.trans bound
    have a := div_le_div_of_nonneg_left (weight_nonneg d z) half bound.le
    have b := div_le_div_of_nonneg_right (weight_envelope (d:=d) (by dsimp [d];omega) z) half.le
    have c := div_le_div_of_nonneg_right (limitWeight_envelope e z) pos.le
    have triangle := abs_sub (weight d z/totalWeight d) (limitWeight e z/Z)
    rw [abs_of_nonneg (div_nonneg (weight_nonneg _ _) tot.le),
      abs_of_nonneg (div_nonneg (limitWeight_nonneg _ _) pos.le)] at triangle
    rw [Real.norm_eq_abs,abs_abs]
    calc _ ≤ weight d z/totalWeight d+limitWeight e z/Z := triangle
         _ ≤ envelope z/(Z/2)+envelope z/Z := add_le_add (a.trans b) c
         _ = _ := by ring
  simpa using tendsto_tsum_of_dominated_convergence (envelope_summable.mul_left (3/Z)) term dom

theorem parityLaw_sum (e : ℕ) : HasSum (parityLaw e) 1 := by
  have law : HasSum (parityLaw e) (parityConstant e/parityConstant e) :=
    (limitWeight_summable e).hasSum.div_const (parityConstant e)
  rwa [div_self (parityConstant_pos e).ne'] at law

#print axioms subgroupLaw_limit

#print axioms totalWeight_limit
#print axioms mass_difference_limit
end
end Erdos722.SlopeLimit