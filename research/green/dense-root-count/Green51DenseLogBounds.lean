import Green51DenseHalfBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Logarithmic bounds for the number of dense one-hole rows with a second root -/

open scoped Pointwise

namespace Green51ExceptionalRoots
open Real Filter
open scoped Topology

theorem log_bounds {m N : ℕ} (hm : 0< m) (lo : 8^m≤2*N)
    (hi : N≤(8*m)^((4*m).sqrt+5)*8^m) :
    let h : ℝ := 8*m
    Real.log 8/8-Real.log 2/h ≤ Real.log N/h ∧
      Real.log N/h ≤ Real.log 8/8+6*(Real.log h/Real.sqrt h) := by
  dsimp only
  let h : ℝ := 8*m
  have hpos : 0< h := by dsimp [h]; positivity
  have hone : 1≤ h := by dsimp [h]; exact_mod_cast (by omega : 1≤8*m)
  have npos : 0 < N := by
    by_contra! hz
    have zero : N=0 := by omega
    rw [zero,mul_zero] at lo
    exact (not_le_of_gt (pow_pos (by decide : (0:ℕ)<8) m)) lo
  have rn : 0<(N:ℝ) := by exact_mod_cast npos
  have low : (8:ℝ)^m≤2*N := by exact_mod_cast lo
  have high : (N:ℝ)≤ h^((4*m).sqrt+5)*8^m := by dsimp [h]; exact_mod_cast hi
  have l := Real.log_le_log (by positivity) low
  have u := Real.log_le_log rn high
  rw [Real.log_pow,Real.log_mul (by norm_num) rn.ne'] at l
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at u
  have sr : (τ : ℕ) → τ*τ≤8*m → (τ:ℝ)≤ Real.sqrt h := by
    intro τ hτ
    apply Real.le_sqrt_of_sq_le
    dsimp [h]
    rw [sq]
    exact_mod_cast hτ
  have s := sr _ ((Nat.sqrt_le (4*m)).trans (by omega))
  have rt : 1≤ Real.sqrt h := by simpa using Real.sqrt_le_sqrt hone
  have lg := Real.log_nonneg hone
  have upper : ((↑((4*m).sqrt+5):ℝ))*Real.log h≤6*Real.sqrt h*Real.log h := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) lg
  have rpos := Real.sqrt_pos.mpr hpos
  change Real.log 8/8-Real.log 2/h ≤ Real.log N/h ∧ Real.log N/h ≤ Real.log 8/8+6*(Real.log h/Real.sqrt h)
  have identity : Real.log 8/8*h=(m:ℝ)*Real.log 8 := by dsimp [h]; ring
  constructor
  · apply (le_div_iff₀ hpos).mpr
    rw [sub_mul,div_mul_cancel₀ _ hpos.ne',identity]
    linarith
  · apply (div_le_iff₀ hpos).mpr
    rw [add_mul,identity]
    have eq : 6*(Real.log h/Real.sqrt h)*h = 6*Real.sqrt h*Real.log h := by
      rw [show 6*(Real.log h/Real.sqrt h)*h=6*Real.log h*(h/Real.sqrt h) by ring,
        show h/Real.sqrt h=Real.sqrt h from (div_eq_iff rpos.ne').mpr (by rw [←sq,Real.sq_sqrt hpos.le])]
      ring
    linarith [eq]

theorem log_rate (m N : ℕ→ℕ) (grow : Tendsto (fun n => (8:ℝ)*m n) atTop atTop)
    (bounds : ∀ᶠ n in atTop, 0< m n ∧ 8^(m n)≤2*N n ∧ N n≤(8*m n)^((4*m n).sqrt+5)*8^(m n)) :
    Tendsto (fun n => Real.log (N n)/((8:ℝ)*m n)) atTop (𝓝 (Real.log 8/8)) := by
  have lo := (tendsto_const_nhds (x:=Real.log 8/8) (f:=atTop (α:=ℕ))).sub (grow.const_div_atTop (Real.log 2))
  have term := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp grow
  have hi := (tendsto_const_nhds (x:=Real.log 8/8) (f:=atTop (α:=ℕ))).add (term.const_mul 6)
  rw [sub_zero] at lo
  simp only [mul_zero,add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [bounds] with n b
    exact (log_bounds b.1 b.2.1 b.2.2).1
  · filter_upwards [bounds] with n b
    simpa only [Real.sqrt_eq_rpow,Function.comp_apply] using (log_bounds b.1 b.2.1 b.2.2).2

end Green51ExceptionalRoots

#print axioms Green51ExceptionalRoots.log_bounds
#print axioms Green51ExceptionalRoots.log_rate
