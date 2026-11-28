import Erdos722HyperplaneCorrection

/-! # Hyperplanes give the first asymptotic correction to the path-family count -/
namespace Erdos722.PathTransport
open Finset Filter Topology BinaryFlats FourPoint QuadSwitch
open scoped Classical
noncomputable section

private theorem block_growth {q : ℕ} (hq : 6≤q) :
    let n := 2^(q+1)
    q+2*n≤blockNumber n/32 := by
  let n := 2^(q+1)
  have n64 : 64≤n := (Nat.pow_le_pow_right (by decide : 0<2) (show 6≤q+1 by omega) : 2^6≤_)
  have big : 2304≤(n-1)*(n-2) := (show 2304≤63*62 by decide).trans (Nat.mul_le_mul (by omega) (by omega))
  have qb : q≤n := (Nat.lt_two_pow_self (n:=q+1)).le.trans' (by omega)
  have f : 24*blockNumber n=n*(n-1)*(n-2) := triple_block_number (q+1)
  have h := Nat.mul_le_mul_left n big
  have b : 96*n≤blockNumber n := by nlinarith only [h,f]
  change q+2*n≤blockNumber n/32
  omega

theorem lower_terms_relative {q : ℕ} (hq : 6≤q) :
    2^q*lowerTerms q≤hyperplaneTerm q := by
  let n := 2^(q+1)
  have expo := block_growth hq
  have pow : 2^q*4^n≤2^(blockNumber n/32) := by
    calc _=2^(q+2*n) := by rw [pow_add,pow_mul];rfl
         _≤_ := Nat.pow_le_pow_right (by decide) expo
  have bound := (Nat.mul_le_mul_right (lowerTerms q) pow).trans (lower_terms_bound (q:=q) (by omega))
  have le : 2^q*lowerTerms q≤planeMass q := by
    have ordered : 4^n*(2^q*lowerTerms q)≤4^n*planeMass q := by
      change 2^q*4^n*lowerTerms q≤4^n*planeMass q at bound
      simpa only [mul_assoc,mul_left_comm,mul_comm] using bound
    exact Nat.le_of_mul_le_mul_left ordered (by positivity)
  have n2 : 2≤n := (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤q+1 by omega) : 2^1≤_)
  have pos : 0<2*(n-1)*3^(2^q) := by
    have nd : 0<n-1 := by omega
    positivity
  exact le.trans (Nat.le_mul_of_pos_left _ pos)

private theorem plane_term_pos (q : ℕ) : 0<hyperplaneTerm q := by
  have n2 : 2≤2^(q+1) := (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤q+1 by omega) : 2^1≤_)
  have nd : 0<2^(q+1)-1 := by omega
  unfold hyperplaneTerm
  rw [plane_mass_formula]
  positivity

/-- After the identity contribution is removed, the ratio to the explicit sum
over the hyperplanes tends to one. The index shift gives a design at every index. -/
theorem first_correction_limit :
    Tendsto (fun k : ℕ => (((fillingClasses ((k+2)+1) (by omega)).card*4^(2^((k+2)+1))-
      55296^blockNumber (2^((k+2)+1)) : ℕ) : ℝ)/hyperplaneTerm (k+2)) atTop (𝓝 1) := by
  have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).comp
    (tendsto_add_atTop_nat 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℕ => (1:ℝ)) tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add decay)
  · filter_upwards with k
    rw [class_decomposition (k+2) (by omega), Nat.add_assoc, Nat.add_sub_cancel_left, Nat.cast_add]
    apply (one_le_div (by exact_mod_cast plane_term_pos (k+2))).mpr
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 4] with k hk
    let q := k+2
    have p : (0:ℝ)<hyperplaneTerm q := by exact_mod_cast plane_term_pos q
    have h : (2:ℝ)^q*(lowerTerms q:ℝ)≤hyperplaneTerm q := by exact_mod_cast lower_terms_relative (q:=q) (by dsimp [q];omega)
    rw [class_decomposition (k+2) (by omega), Nat.add_assoc, Nat.add_sub_cancel_left, Nat.cast_add]
    change (_+_)/(hyperplaneTerm q:ℝ)≤1+((2:ℝ)^q)⁻¹
    rw [add_div,div_self (ne_of_gt p)]
    apply add_le_add_right
    rw [div_le_iff₀ p,←div_eq_inv_mul,le_div_iff₀ (by positivity : 0<(2:ℝ)^q)]
    simpa only [mul_comm] using h

#print axioms lower_terms_relative
#print axioms first_correction_limit
end
end Erdos722.PathTransport
