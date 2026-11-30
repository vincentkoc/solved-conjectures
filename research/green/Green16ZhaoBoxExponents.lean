import Green16ZhaoDigitBoxBudget

/-! # Digit families excluded from the exponent in Zhao's question -/

namespace Green16ZhaoBoxExponents

open Finset Filter Real Green16 Green16ZhaoDigitBoxBudget
open scoped Topology

theorem growth {n m : ℕ} (w : Fin n → ℕ) (o : ℕ) (S : Finset ℕ)
    (box : ∀ s∈S,∃ x : Digits n m,s=o+∑ i,w i*(x i).val) (free : ZhaoSolutionFree S) :
    (S.card:ℝ)≤2*(sqrt (2*m+1:ℝ))^n := by
  have qpos : (1:ℝ)≤2*m+1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
  have u : 1≤ sqrt (2*m+1:ℝ) := (Real.one_le_sqrt).mpr qpos
  have v : (1:ℝ)≤(sqrt (2*m+1:ℝ))^n := one_le_pow₀ u
  rcases S.card.eq_zero_or_pos with zero|pos
  · simp [zero]
  have b := (budget w o S box free).trans (Nat.sub_le ..)
  have cast : (S.card:ℝ)*((S.card:ℝ)-1)≤(2*m+1:ℝ)^n := by
    have t : (S.card:ℝ)*((S.card-1:ℕ):ℝ)≤(2*m+1:ℝ)^n := by exact_mod_cast b
    simpa only [Nat.cast_sub pos,Nat.cast_one] using t
  have k1 : 1≤(S.card:ℝ) := by exact_mod_cast pos
  have sq : ((sqrt (2*m+1:ℝ))^n)^2=(2*m+1:ℝ)^n := by
    rw [←pow_mul,Nat.mul_comm n 2,pow_mul,Real.sq_sqrt (by positivity)]
  by_contra! no
  nlinarith [mul_pos (sub_pos.mpr no) (show 0<(S.card:ℝ)+(sqrt (2*m+1:ℝ))^n by linarith),
    mul_nonneg (sub_nonneg.mpr v) (show 0≤(S.card:ℝ) by positivity)]

theorem obstructs {b m : ℕ} (base : 1<b) (gap : (2*m+1)^3<b^2) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ n : ℕ in atTop, ∀ (w : Fin n → ℕ) (o : ℕ) (S : Finset ℕ),
      (∀ s∈S,∃ x : Digits n m,s=o+∑ i,w i*(x i).val) → ZhaoSolutionFree S →
        (S.card:ℝ)≤((b:ℝ)^n)^(1/3-η) := by
  let r := sqrt (2*m+1:ℝ)
  have rp : 0<r := by dsimp [r]; positivity
  have b1 : 1<(b:ℝ) := by exact_mod_cast base
  have bp : 0<(b:ℝ) := by linarith
  have bl := log_pos b1
  have g : (2*m+1:ℝ)^3<(b:ℝ)^2 := by exact_mod_cast gap
  have l := log_lt_log (by positivity) g
  rw [log_pow,log_pow] at l
  norm_num at l
  have near : log r < log b / 3 := by dsimp [r]; rw [log_sqrt (by positivity)]; linarith
  let η := (1/3-log r/log b)/2
  have low : log r/log b<1/3 := (div_lt_iff₀ bl).mpr (by linarith)
  have ep : 0<η := by dsimp [η]; linarith
  let a := (b:ℝ)^(1/3-η)
  have ap : 0<a := rpow_pos_of_pos bp _
  have lt : r<a := by
    apply (log_lt_log_iff rp ap).mp
    rw [show log a=(1/3-η)*log b by exact log_rpow bp _]
    dsimp [η]
    field_simp
    linarith
  have ratio : 1<a/r := (one_lt_div rp).mpr lt
  have tends := tendsto_pow_atTop_atTop_of_one_lt ratio
  refine ⟨η,ep,?_⟩
  filter_upwards [tends.eventually_ge_atTop 2] with n hn
  intro w o S box free
  apply (growth w o S box free).trans
  change 2*r^n≤_
  rw [div_pow] at hn
  have le := (le_div_iff₀ (pow_pos rp n)).mp hn
  calc
    _ ≤ a^n := le
    _ = _ := by
      change ((b:ℝ)^(1/3-η))^n=((b:ℝ)^n)^(1/3-η)
      rw [←rpow_mul_natCast,←rpow_natCast_mul]
      rw [mul_comm]
      all_goals exact bp.le

end Green16ZhaoBoxExponents

#print axioms Green16ZhaoBoxExponents.obstructs
