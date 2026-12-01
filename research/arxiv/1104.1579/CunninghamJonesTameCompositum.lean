import CunninghamJonesTameGaloisOrders
import Mathlib.Data.Nat.GCD.Basic

/-! The local splitting fields of two odd binomials with constant two
generate the field for the least common multiple of their exponents. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField
open scoped Classical
noncomputable section

abbrev radicalClosure (e : ℕ) := localSplitting (binomial e)

theorem root_mem_binomial {e : ℕ} (ep : 0<e) (u : Dyadic) :
    u∈(binomial e).rootSet Dyadic ↔ u^e=2 := by
  rw [(monic_X_pow_sub_C (2:ℚ_[2]) ep.ne').mem_rootSet]
  simp [sub_eq_zero,map_ofNat]

theorem closure_mono {a b : ℕ} (bp : 0<b) (dv : a∣b) : radicalClosure a≤radicalClosure b := by
  have ap := Nat.pos_of_dvd_of_pos dv bp
  obtain ⟨k,hk⟩ := dv
  have kp : 0<k := by
    by_contra! h
    have z : k=0 := by omega
    rw [z,mul_zero] at hk
    omega
  apply IntermediateField.adjoin_le_iff.mpr
  intro v hv
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq v kp
  have p : u^b=2 := by rw [hk,mul_comm, pow_mul,hu];exact (root_mem_binomial ap _).mp hv
  rw [←hu]
  exact pow_mem (IntermediateField.subset_adjoin _ _ ((root_mem_binomial bp _).mpr p)) k

theorem power_membership {K L : Type*} [Field K] [Field L] [Algebra K L]
    (F : IntermediateField K L) {v : L} (vn : v≠0) {a b : ℕ} (cop : a.Coprime b)
    (ha : v^a∈F) (hb : v^b∈F) : v∈F := by
  have e : (a:ℤ)*a.gcdA b+(b:ℤ)*a.gcdB b=1 := by
    rw [←Nat.gcd_eq_gcd_ab,cop.gcd_eq_one];rfl
  have ma := F.pow_mem ha (a.gcdA b)
  have mb := F.pow_mem hb (a.gcdB b)
  have s := F.mul_mem ma mb
  rw [←zpow_natCast v a,←zpow_natCast v b,←zpow_mul,←zpow_mul,←zpow_add₀ vn,e,zpow_one] at s
  exact s

theorem radical_compositum {a b : ℕ} (ap : 0<a) (bp : 0<b) :
    radicalClosure a ⊔ radicalClosure b=radicalClosure (a.lcm b) := by
  have lp := Nat.lcm_pos ap bp
  apply le_antisymm (sup_le (closure_mono lp (Nat.dvd_lcm_left ..)) (closure_mono lp (Nat.dvd_lcm_right ..)))
  apply IntermediateField.adjoin_le_iff.mpr
  intro v hv
  have root := (root_mem_binomial lp v).mp hv
  have vn : v≠0 := by intro z;rw [z,zero_pow lp.ne'] at root;norm_num at root
  let g := a.gcd b
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ ap
  have aeq : a/g*b=a.lcm b := by
    apply Nat.eq_of_mul_eq_mul_left gp
    rw [←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),Nat.gcd_mul_lcm]
  have beq : b/g*a=a.lcm b := by
    apply Nat.eq_of_mul_eq_mul_left gp
    rw [←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right a b),Nat.gcd_mul_lcm,mul_comm]
  apply power_membership _ vn (Nat.coprime_div_gcd_div_gcd gp)
  · apply (le_sup_right : radicalClosure b≤radicalClosure a ⊔ radicalClosure b)
    exact IntermediateField.subset_adjoin _ _ ((root_mem_binomial bp _).mpr (by rw [←pow_mul,aeq,root]))
  · apply (le_sup_left : radicalClosure a≤radicalClosure a ⊔ radicalClosure b)
    exact IntermediateField.subset_adjoin _ _ ((root_mem_binomial ap _).mpr (by rw [←pow_mul,beq,root]))

#print axioms power_membership
#print axioms radical_compositum
end
end CunninghamChain.JonesFactorCounting.TameFields
