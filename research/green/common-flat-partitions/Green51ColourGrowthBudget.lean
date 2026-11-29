import Mathlib

/-! # Growth below the joint colour and erasure boundary -/

open scoped Pointwise

open Filter Real
open scoped Topology
namespace Green51ColouredSubbases

theorem colour_room (L t : ℕ → ℕ) (a b : ℝ) (gap : 2*b+a<log 2)
    (posL : ∀ᶠ n in atTop,0<L n)
    (hL : Tendsto (fun n : ℕ => log (L n:ℝ)/n) atTop (𝓝 b))
    (ht : Tendsto (fun n : ℕ => log ((t n:ℝ)+1)/n) atTop (𝓝 a)) :
    ∀ᶠ n in atTop,L n ≤ 2^n ∧ 64*n*(L n)^2*(t n+n+1) ≤ 2^n*Nat.log 16 n := by
  have small : Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_one] using
      ((isLittleO_log_rpow_atTop (r:=1) (by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have total := (((tendsto_const_div_atTop_nhds_zero_nat (log 128)).add
    (small.const_mul 2)).add (hL.const_mul 2)).add ht
  have sums : Tendsto (fun n : ℕ => log 128/n+2*(log (n:ℝ)/n)+2*(log (L n:ℝ)/n)+
      log ((t n:ℝ)+1)/n) atTop (𝓝 (2*b+a)) := by simpa only [mul_zero,add_zero,zero_add] using total
  filter_upwards [sums.eventually_lt_const gap,posL,eventually_ge_atTop 16] with n hl lp hn
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have pos' : 0<(L n:ℝ) := by exact_mod_cast lp
  have cmp : log (128*(n:ℝ)^2*(L n:ℝ)^2*((t n:ℝ)+1)) ≤ log ((2:ℝ)^n) := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    field_simp at hl
    nlinarith only [hl]
  have upper : 128*n^2*(L n)^2*(t n+1) ≤ 2^n := by
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp cmp
  have room : L n ≤ 2^n := by
    calc L n ≤ (L n)^2 := by nlinarith only [Nat.one_le_pow 2 _ lp,Nat.mul_le_mul_left (L n) lp]
         _ ≤ 128*n^2*(L n)^2*(t n+1) := by
          refine (Nat.le_mul_of_pos_left _ (by positivity : 0<128*n^2)).trans ?_
          exact Nat.le_mul_of_pos_right _ (by omega)
         _ ≤ _ := upper
  have row : t n+n+1 ≤ 2*n*(t n+1) := by nlinarith only [Nat.mul_le_mul_right (t n) (show 1≤n by omega),hn]
  refine ⟨room,(le_trans ?_ upper).trans (Nat.le_mul_of_pos_right _ (Nat.log_pos (by decide) hn))⟩
  calc 64*n*(L n)^2*(t n+n+1) ≤ 64*n*(L n)^2*(2*n*(t n+1)) := by gcongr
       _ = _ := by ring

end Green51ColouredSubbases

#print axioms Green51ColouredSubbases.colour_room
