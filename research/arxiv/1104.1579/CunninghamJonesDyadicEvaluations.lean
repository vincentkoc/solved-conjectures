import CunninghamJonesDyadicFactorLifts
import Mathlib.NumberTheory.Padics.Complex

/-! Integral evaluation at the roots of the limiting Jones trinomial over the dyadic closure. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial

abbrev Dyadic := PadicAlgCl 2
noncomputable def atRoot (z : Dyadic) : ℤ[X] →+* Dyadic := eval₂RingHom (Int.castRingHom Dyadic) z
noncomputable def radius (s : ℕ) : ℝ := (1/2:ℝ)^s

theorem int_norm (k : ℤ) : ‖(k:Dyadic)‖=‖(k:ℚ_[2])‖ := by
  simpa only [PadicAlgCl.coe_eq,map_intCast] using PadicAlgCl.norm_extends 2 (k:ℚ_[2])

theorem norm_dvd {k : ℤ} {s : ℕ} : ‖(k:Dyadic)‖≤radius s ↔ (2:ℤ)^s∣k := by
  rw [int_norm]
  simpa [radius,zpow_neg,one_div] using Padic.norm_int_le_pow_iff_dvd (p:=2) k s

theorem norm_three : ‖(3:Dyadic)‖=1 := by
  have h := Padic.norm_natCast_eq_one_iff (p:=2) (n:=3)
  simpa only [Nat.cast_ofNat,Int.cast_ofNat] using (int_norm 3).trans (h.mpr (by decide))

theorem integral_eval {z : Dyadic} (small : ‖z‖≤1) (A : ℤ[X]) : ‖atRoot z A‖≤1 := by
  induction A using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
  | monomial n k =>
    change ‖eval₂ (Int.castRingHom Dyadic) z (monomial n k)‖≤1
    rw [eval₂_monomial,norm_mul,norm_pow]
    exact mul_le_one₀ ((int_norm k).le.trans (Padic.norm_int_le_one _)) (by positivity)
      (pow_le_one₀ (norm_nonneg _) small)

theorem small_root {j : ℕ} (hj : 0<j) {z : Dyadic} (zero : atRoot z (limitForm j)=0) : ‖z‖≤1 := by
  have eq : (3:Dyadic)*z^(j+1)=z+2 := by
    change eval₂ (Int.castRingHom Dyadic) z (limitForm j)=0 at zero
    simp [limitForm] at zero
    linear_combination zero
  have ne := congrArg norm eq
  rw [norm_mul,norm_three,one_mul,norm_pow] at ne
  have small : ‖(2:Dyadic)‖≤1 := (int_norm 2).le.trans (Padic.norm_int_le_one _)
  by_contra! big
  have cmp : ‖z‖^(j+1)≤‖z‖ := ne.le.trans ((IsUltrametricDist.norm_add_le_max ..).trans
    (max_le le_rfl (small.trans big.le)))
  rw [pow_succ] at cmp
  have high := one_lt_pow₀ big hj.ne'
  nlinarith [mul_pos (sub_pos.mpr high) (lt_trans zero_lt_one big)]

theorem congruent_eval {s : ℕ} {A B : ℤ[X]} (same : A.map (reduction s)=B.map (reduction s))
    {z : Dyadic} (small : ‖z‖≤1) : ‖atRoot z (A-B)‖≤radius s := by
  have div : C ((2:ℤ)^s)∣A-B := (C_dvd_iff_dvd_coeff ..).mpr fun i => by
    have h := congrArg (fun F : (ZMod (2^s))[X] => F.coeff i) same.symm
    simp only [coeff_map] at h
    rw [coeff_sub]
    exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp h
  obtain ⟨P,hP⟩ := div
  rw [hP,map_mul,norm_mul]
  have eq : atRoot z (C ((2:ℤ)^s))=((2:ℤ)^s:ℤ) := by
    change eval₂ (Int.castRingHom Dyadic) z (C ((2:ℤ)^s))=_
    rw [eval₂_C];rfl
  rw [eq]
  exact mul_le_of_le_one_right (by positivity) (integral_eval small P) |>.trans
    (norm_dvd.mpr (dvd_refl _))

#print axioms norm_dvd
#print axioms integral_eval
#print axioms small_root
#print axioms congruent_eval
end CunninghamChain.JonesFactorCounting
