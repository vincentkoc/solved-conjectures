import Mathlib

/-! # Sample and translate sizes on complementary finite power slices -/

open Filter Topology Real

namespace Green39PowerSliceSizes

noncomputable def count (θ : ℝ) (N : ℕ) : ℕ := ⌊(N:ℝ)^θ⌋₊

noncomputable def budget (θ d : ℝ) (N : ℕ) : ℕ := ⌊d*(N:ℝ)^(1-θ)*log N⌋₊

theorem grows {θ : ℝ} (tp : 0<θ) : Tendsto (count θ) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop tp).comp tendsto_natCast_atTop_atTop)

theorem product {N : ℕ} (np : 0<(N:ℝ)) (θ : ℝ) : (N:ℝ)^θ*(N:ℝ)^(1-θ)=N := by
  rw [←rpow_add np,show θ+(1-θ)=1 by ring,rpow_one]

structure Sizes (θ : ℝ) (N : ℕ) : Prop where
  order : 2≤N
  sample_pos : 0<count θ N
  sample_le_test : count θ N ≤ count (1-θ) N
  volume : count θ N * count (1-θ) N ≤ N
  rounded : 3/4*(N:ℝ)^(1-θ) ≤ count (1-θ) N
  lower_log : log (N:ℝ) ≤ 3*log (count (1-θ) N)
  upper_log : log (count (1-θ) N:ℝ) ≤ (1-θ)*log N

theorem sizes {θ : ℝ} (tp : 0<θ) (half : θ≤1/2) : ∀ᶠ N : ℕ in atTop, Sizes θ N := by
  have qp : 0<1-θ := by linarith
  have top := (tendsto_rpow_atTop qp).comp tendsto_natCast_atTop_atTop
  have lg : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually_ge_atTop (4:ℝ),lg.eventually_ge_atTop (6*log 2),
    (grows tp).eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with N big zlarge kp two
  let y := (N:ℝ)^(1-θ)
  let h := count (1-θ) N
  have nn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have no : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have z : 0≤log (N:ℝ) := log_nonneg no
  have yp : 0<y := rpow_pos_of_pos nn _
  have low : y<(h:ℝ)+1 := Nat.lt_floor_add_one _
  have up : (h:ℝ)≤y := Nat.floor_le yp.le
  have strip : 3/4*y ≤ h := by change (4:ℝ)≤y at big;linarith only [big,low]
  have hp : 0<(h:ℝ) := by linarith only [yp,strip]
  have xup : (count θ N:ℝ)≤(N:ℝ)^θ := Nat.floor_le (rpow_pos_of_pos nn _).le
  have order := rpow_le_rpow_of_exponent_le no (show θ ≤ 1-θ by linarith)
  have vol := (mul_le_mul xup up (show 0≤(h:ℝ) by positivity) (rpow_pos_of_pos nn _).le).trans_eq (product nn θ)
  refine ⟨two,kp,Nat.floor_le_floor order,by exact_mod_cast vol,strip,?_,?_⟩
  · have two' : 2 ≤ exp (log (N:ℝ)/6) := (log_le_iff_le_exp (by norm_num)).mp (by linarith only [zlarge])
    have step : exp (log (N:ℝ)/3)*exp (log (N:ℝ)/6) ≤ y := by
      dsimp only [y]
      rw [←exp_add,rpow_def_of_pos nn]
      apply exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left half z]
    have sm : exp (log (N:ℝ)/3)≤h := by nlinarith only [mul_le_mul_of_nonneg_left two' (exp_pos (log (N:ℝ)/3)).le,step,strip,yp]
    have his := (le_log_iff_exp_le hp).mpr sm
    linarith only [his]
  · have cmp := log_le_log hp up
    simpa [h,y,log_rpow nn,mul_comm] using cmp

#print axioms grows
#print axioms product
#print axioms sizes

end Green39PowerSliceSizes
