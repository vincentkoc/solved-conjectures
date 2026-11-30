import Green53HammingRadiusCodimension

/-! # An explicit logarithmic window of radii -/

open scoped Pointwise

open Finset Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking
namespace Green53GrowingRadiusCodimension
open scoped Classical

def radius_scale (K : ℕ) := max (6*K) (cap_scale K)

theorem scale_admission {K n R s : ℕ} (hk : 0<K) (enough : 3≤ s) (rad : n+s=2*(R+1))
    (schedule : radius_scale K*2^(K*s)≤n) :
    admissible_budget K n s ∧ R≤n/2+n/cap_scale K := by
  let X := 2^(K*s)
  have sx : s≤X := (Nat.le_mul_of_pos_left s hk).trans (Nat.lt_two_pow_self (n:=K*s)).le
  have le : 6*K*X≤n := (Nat.mul_le_mul_right X (le_max_left ..)).trans schedule
  have d : codimension_budget K s-1≤K*s := by
    apply (Nat.sub_le ..).trans
    exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have power : 2^(codimension_budget K s-1)≤X := Nat.pow_le_pow_right (by decide) d
  have xpos : 0<X := by dsimp [X]; positivity
  have ar : 2+2^(codimension_budget K s-1)≤3*X := by omega
  have ent : 2*(K*(2+2^(codimension_budget K s-1)))≤n := by
    have h := Nat.mul_le_mul_left (2*K) ar
    nlinarith only [h,le]
  have cap : 0<cap_scale K := by unfold cap_scale Green53BasisHoles.hole_scale; positivity
  have sc : s*cap_scale K≤n := by
    simpa only [Nat.mul_comm s] using (Nat.mul_le_mul (le_max_right (6*K) (cap_scale K)) sx).trans schedule
  have small := (Nat.le_div_iff_mul_le cap).mpr sc
  exact ⟨⟨enough,small.trans (Nat.div_le_self ..),ent⟩,by omega⟩

end Green53GrowingRadiusCodimension

#print axioms Green53GrowingRadiusCodimension.radius_scale
#print axioms Green53GrowingRadiusCodimension.scale_admission
