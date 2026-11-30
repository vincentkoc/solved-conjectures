import Green51FullOmissionDiscrepancy

/-! # Calibrating the Bernoulli rate to the expected vacancy count -/

open scoped Pointwise

namespace Green51GrowingOmissionLaw
open Finset Real
open scoped Classical

theorem attain_mean (n : ℕ) {L : ℝ} (lo : 0≤L) (hi : L≤(sites n).card) :
    ∃ p∈Set.Icc (0:ℝ) 1, hole_mean n p=L := by
  have cnt : Continuous (hole_mean n) := by unfold hole_mean vacancy single_cell; fun_prop
  apply intermediate_value_Icc' (show (0:ℝ)≤1 by norm_num) cnt.continuousOn
  simpa [hole_mean,vacancy,single_cell] using And.intro lo hi

theorem mean_controls_density {n : ℕ} {p : ℝ} (lo : 0≤p) (hi : p≤1)
    (live : 1≤hole_mean n p) : (2:ℝ)^n*p^2≤(n:ℝ)+2 := by
  let k := (2:ℝ)^n
  have kp : 0<k := by dsimp [k]; positivity
  have cell : 0≤1-p^2 := by nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]
  have prob : vacancy n p≤Real.exp (-(2*k*p^2)) := by
    unfold vacancy single_cell
    rw [←pow_mul]
    calc _ ≤ (Real.exp (-p^2))^(2*2^n) :=
             pow_le_pow_left₀ cell (by linarith [Real.add_one_le_exp (-p^2)]) _
         _ = _ := by rw [←Real.exp_nat_mul]; congr 1; push_cast; dsimp [k]; ring
  have count : ((sites n).card:ℝ)≤Real.exp ((n:ℝ)+2) := by
    have h : (sites n).card ≤ 2^(n+2) := by rw [sites_card,pow_add]; omega
    calc _ ≤ (2:ℝ)^(n+2) := by exact_mod_cast h
         _ ≤ (Real.exp 1)^(n+2) :=
             pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
         _ = _ := by rw [←Real.exp_nat_mul]; simp
  have hh : Real.exp 0≤Real.exp (((n:ℝ)+2) + -(2*k*p^2)) := by
    rw [Real.exp_zero,Real.exp_add]
    apply live.trans
    exact mul_le_mul count prob (pow_nonneg (sq_nonneg _) _) (Real.exp_pos _).le
  have hh' := Real.exp_le_exp.mp hh
  change k*p^2≤_
  linarith [mul_nonneg kp.le (sq_nonneg p)]

theorem cubic_scale_bound {n : ℕ} {p : ℝ} (lo : 0≤p) (hi : p≤1) (live : 1≤hole_mean n p) :
    ((2:ℝ)^n*p^3)^2 ≤ ((n:ℝ)+2)^3/(2:ℝ)^n := by
  have h := pow_le_pow_left₀ (mul_nonneg (show (0:ℝ)≤2^n by positivity) (sq_nonneg p))
    (mean_controls_density lo hi live) 3
  apply (le_div_iff₀ (by positivity)).mpr
  convert h using 1 <;> ring

end Green51GrowingOmissionLaw

#print axioms Green51GrowingOmissionLaw.attain_mean
#print axioms Green51GrowingOmissionLaw.mean_controls_density
#print axioms Green51GrowingOmissionLaw.cubic_scale_bound
