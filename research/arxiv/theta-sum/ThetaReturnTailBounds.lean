import ThetaInducedReturnWeights

/-! A summable fractional return moment and an inverse-square lower tail along one exit branch. -/
noncomputable section
open Set Finset Real
namespace Arxiv.«2501.03234».ThetaReturnTailBounds
open ThetaPrefixCylinderMoment ThetaInducedReturnWeights ThetaNeutralReturnRun ThetaInducedPrefixDensity

lemma as_weight (s i : ℕ) (b : Bool) (x : ℝ) :
    prob s i b x = (digit i b x/den s (digit i b x))^2*(rho (target s i b x)/rho x) := by
  unfold prob derivative jac
  ring

theorem upper (s i : ℕ) (b : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    prob s i b x ≤ 8*(1/(((s : ℝ)+1)*((i : ℝ)+1)))^2 := by
  let a := digit i b x
  have ha := digit_bounds i b hx
  have hp := zero_lt_one.trans_le (den_ge (s := s) (digit_mem i b hx).2.le)
  have hx' := rho_bounds hx
  have hy := rho_bounds (target_mem s i b hx)
  have hρ : rho (target s i b x)/rho x ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hg : ((s : ℝ)+1)/2 ≤ den s a := by
    unfold den
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (sub_nonneg.mpr ha.2.1),Nat.cast_nonneg (α := ℝ) s]
  have hu : a/den s a ≤ 2/(((s : ℝ)+1)*((i : ℝ)+1)) := by
    apply (div_le_div_of_nonneg_right ha.2.2 hp.le).trans
    rw [div_le_div_iff₀ hp (by positivity)]
    have hi : ((i : ℝ)+1) ≠ 0 := by positivity
    calc
      _ = (s : ℝ)+1 := by field_simp
      _ ≤ _ := by linarith only [hg]
  rw [as_weight]
  exact (mul_le_mul (pow_le_pow_left₀ (div_nonneg ha.1.le hp.le) hu 2) hρ
    (div_nonneg (by linarith only [hy.1]) (by linarith only [hx'.1])) (by positivity)).trans_eq (by ring)

theorem lower (s : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    1/(18*((s : ℝ)+1)^2) ≤ prob s 0 false x := by
  let a := digit 0 false x
  have ha : 1/3 ≤ a := by
    simp only [a,digit,Bool.false_eq_true,if_false,ThetaPrefixCellIntegral.dec,Nat.cast_zero,zero_add,mul_one]
    rw [one_div]
    exact (inv_le_inv₀ (by norm_num) (by linarith [hx.1])).mpr (by linarith [hx.2])
  have hd := den_le (s := s) (digit_bounds 0 false hx).1.le
  have hp := zero_lt_one.trans_le (den_ge (s := s) (digit_mem 0 false hx).2.le)
  have hx' := rho_bounds hx
  have hy := rho_bounds (target_mem s 0 false hx)
  have hρ : 1/2 ≤ rho (target s 0 false x)/rho x := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hlo : (1/3)/((s : ℝ)+1) ≤ a/den s a :=
    (div_le_div_of_nonneg_left (by norm_num) hp hd).trans (div_le_div_of_nonneg_right ha hp.le)
  rw [as_weight]
  calc
    _ = ((1/3)/((s : ℝ)+1))^2*(1/2) := by field_simp; ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hlo 2) hρ (by norm_num) (sq_nonneg _)

def bound : ℝ := (8 : ℝ)^(3/4 : ℝ)*2*(∑' i : ℕ, coeff i)^2

lemma fractional (s i : ℕ) (b : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (prob s i b x)^(3/4 : ℝ) ≤ (8 : ℝ)^(3/4 : ℝ)*(coeff s*coeff i) := by
  apply (Real.rpow_le_rpow (prob_pos s i b hx).le (upper s i b hx) (by norm_num : 0 ≤ (3/4 : ℝ))).trans_eq
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul (by positivity)]
  norm_num [coeff,Real.div_rpow,Real.mul_rpow,show 0 ≤ (s : ℝ)+1 by positivity,
    show 0 ≤ (i : ℝ)+1 by positivity, div_eq_mul_inv, Real.inv_rpow, mul_comm]

theorem moment (L K : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∑ i ∈ range K, ∑ b : Bool, ∑ s ∈ range L, (prob s i b x)^(3/4 : ℝ)) ≤ bound := by
  have hs := fun N => summable_coeff.sum_le_tsum (range N) (fun k _ => (coeff_pos k).le)
  apply (sum_le_sum fun i _ => sum_le_sum fun b _ => sum_le_sum fun s _ => fractional s i b hx).trans
  simp only [Fintype.sum_bool,← two_mul,← mul_sum,← sum_mul]
  unfold bound
  have h := mul_le_mul (hs L) (hs K) (sum_nonneg fun i _ => (coeff_pos i).le) (tsum_nonneg fun i => (coeff_pos i).le)
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (8 : ℝ)^(3/4 : ℝ)*2 by positivity)
  linarith only [hh]

#print axioms lower
#print axioms moment
end Arxiv.«2501.03234».ThetaReturnTailBounds
