import HosoyaSplitIntegralRadicals
import Mathlib.FieldTheory.KummerExtension

/-! Splitting and separability tests for the two integral radical polynomials. -/

namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Polynomial HosoyaRadicalClasses QuinticTests
noncomputable section

private theorem unit_scale {K : Type*} [Field K] (h : (11:K)≠0) (b : Bool) :
    (scale b:K)≠0 := by cases b <;> simp [scale,h]

private theorem inverse_pair {K : Type*} [Field K] (two : (2:K)≠0) (eleven : (11:K)≠0)
    {s : K} (hs : s^2=5) (b : Bool) :
    torusValue s b * torusValue (-s) b=1 := by
  have h22 : (22:K)≠0 := by simpa only [show (22:K)=2*11 by norm_num] using mul_ne_zero two eleven
  cases b <;> simp only [torusValue,Bool.false_eq_true,if_false,if_true] <;>
    field_simp <;> ring_nf <;> rw [hs] <;> norm_num

/-- In a split phase, complete splitting tests precisely whether the chosen
torus coordinate admits the required radical in the ground field. -/
theorem toric_split_iff {K : Type*} [Field K] (two : (2:K)≠0) (eleven : (11:K)≠0)
    {s : K} (hs : s^2=5) {n : ℕ} (hn : 0<n) {z : K} (prim : IsPrimitiveRoot z n) (b : Bool) :
    (toric K n b).Splits ↔ ∃ x : K, x^n=torusValue s b := by
  let D : K := scale b
  have dn : D≠0 := unit_scale eleven b
  rw [toric_factors two eleven hs hn b]
  constructor
  · intro sp
    have nz (a : K) : X^n-C (D^n*a)≠0 := (monic_X_pow_sub_C _ hn.ne').ne_zero
    have part := sp.of_dvd (mul_ne_zero (nz _) (nz _)) (dvd_mul_right _ _)
    obtain ⟨r,hr⟩ := part.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by
      rw [natDegree_X_pow_sub_C]; exact hn.ne'))
    have power : r^n=D^n*torusValue s b := by simpa [sub_eq_zero] using hr
    exact ⟨r/D,by rw [div_pow,power]; field_simp⟩
  · rintro ⟨x,hx⟩
    have inv := eq_inv_of_mul_eq_one_right (inverse_pair two eleven hs b)
    apply Splits.mul
    · apply X_pow_sub_C_splits_of_isPrimitiveRoot prim (α:=D*x)
      rw [mul_pow,hx]
    · apply X_pow_sub_C_splits_of_isPrimitiveRoot prim (α:=D*x⁻¹)
      rw [mul_pow,inv_pow,hx,inv]

private theorem coprime_bins {K : Type*} [Field K] {u v : K} (h : v≠u) (n : ℕ) :
    IsCoprime (X^n-C u) (X^n-C v) := by
  let d := (v-u)⁻¹
  refine ⟨C d,-C d,?_⟩
  calc
    _ = C d*(C v-C u) := by ring
    _ = 1 := by rw [←map_sub,←map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr h),map_one]

theorem toric_separable {n : ℕ} (hn : 0<n) (b : Bool) : (toric ℚ n b).Separable := by
  let s := 2*phi-1
  have hs : s^2=5 := torus_coordinates.1
  have sn : s≠0 := by intro z; norm_num [z] at hs
  have sep : torusValue (-s) b≠torusValue s b := by
    cases b <;> simp only [torusValue,Bool.false_eq_true,if_false,if_true] <;>
      intro same <;> apply sn <;> field_simp at same
    · linear_combination same / (-2)
    · linear_combination same / (-14)
  have pair := inverse_pair (K:=Golden) (by norm_num) (by norm_num) hs b
  have unit (b' : Bool) : (scale b':Golden)≠0 := unit_scale (by norm_num) b'
  apply (separable_map (algebraMap ℚ Golden)).mp
  rw [toric_map,toric_factors (by norm_num) (by norm_num) hs hn]
  apply Separable.mul
  · exact separable_X_pow_sub_C _ (by exact_mod_cast hn.ne') (mul_ne_zero (pow_ne_zero _ (unit b))
      (left_ne_zero_of_mul (ne_zero_of_eq_one pair)))
  · exact separable_X_pow_sub_C _ (by exact_mod_cast hn.ne') (mul_ne_zero (pow_ne_zero _ (unit b))
      (right_ne_zero_of_mul (pair ▸ one_ne_zero)))
  · exact coprime_bins (fun h => sep (mul_left_cancel₀ (pow_ne_zero _ (unit b)) h)) n

#print axioms toric_split_iff
#print axioms toric_separable
end
end Arxiv.«2211.10788».HosoyaSplitDensity
