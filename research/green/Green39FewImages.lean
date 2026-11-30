import Green39AffineEntropy

/-! # Uniform lower bound for full affine coverage with a logarithmic number of images -/

open Real Filter Topology Finset Green39CountingAffineCovers Green39AffineEntropy
open Green39IndependentSliceProbability
open scoped Classical

namespace Green39FewImages

private theorem size_dominates :
    ∀ᶠ z : ℝ in atTop, 12*(z+1)^2 ≤ exp z := by
  have decay := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℕ) 1 zero_lt_one
  simp only [rpow_natCast,neg_one_mul] at decay
  filter_upwards [decay.eventually_lt_const (show (0:ℝ)<1/48 by norm_num),eventually_ge_atTop (1:ℝ)] with z hz one
  rw [exp_neg,←div_eq_mul_inv] at hz
  have cross := (div_lt_div_iff₀ (exp_pos z) (by norm_num : (0:ℝ)<48)).mp hz
  nlinarith [mul_nonneg (sub_nonneg.mpr one) (show 0≤3*z+1 by linarith)]

theorem sqrt_log_cap {k p : ℕ} [NeZero p] (eq : p.sqrt=k) (kp : 1≤k) :
    log (p:ℝ) ≤ 2*log (k:ℝ) + log 4 := by
  have bound : (p:ℝ)≤ 4*(k:ℝ)^2 := by
    have h : (p:ℝ) ≤ ((k:ℝ)+1)^2 := by
      exact_mod_cast (show p≤(k+1)^2 by simpa [←eq] using (Nat.lt_succ_sqrt' p).le)
    have pos : (1:ℝ)≤k := by exact_mod_cast kp
    nlinarith [mul_nonneg (sub_nonneg.mpr pos) (show 0≤3*(k:ℝ)+1 by positivity)]
  have pp : (0:ℝ)<p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have kk : (0:ℝ)<k := by exact_mod_cast kp
  have h := log_le_log pp bound
  rw [log_mul (by norm_num) (by positivity),log_pow] at h
  push_cast at h
  linarith only [h]

theorem few_images {a : ℝ} (half : a<1/2) :
    ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) [NeZero p], p.sqrt=k → ∀ c : ℕ, 0<c → (c:ℝ)≤a*log k →
      chance (complete p c) k ≤ 1/(k:ℝ) := by
  have top : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually (dominates half),top.eventually size_dominates,
    top.eventually_ge_atTop (1:ℝ),top.eventually_ge_atTop (log 4),eventually_ge_atTop (1:ℕ)] with k dom large one four kp
  intro p _ eq c cp budget
  have cc : (0:ℝ)<c := by exact_mod_cast cp
  have kk : (0:ℝ)<k := by exact_mod_cast kp
  have pp : (0:ℝ)<p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have cz : (c:ℝ)≤ log k := by nlinarith only [budget,mul_le_mul_of_nonneg_right (show a≤1 by linarith) (zero_le_one.trans one)]
  rw [exp_log kk] at large
  have big : 12*(c+1)^2 ≤ k := by
    have hr : (12:ℝ)*((c:ℝ)+1)^2 ≤ k := le_trans (by gcongr) large
    exact_mod_cast hr
  have tail := cover_probability (p:=p) cp big (eq ▸ Nat.sqrt_le' p)
  have loss := entropy_bound one cc budget half dom
  rw [exp_log kk] at loss
  have initial : (2*c:ℝ)*log p ≤ 8*c*log k := by
    have cap := sqrt_log_cap eq kp
    nlinarith only [mul_le_mul_of_nonneg_left (show log (p:ℝ)≤4*log k by linarith only [cap,four,one]) cc.le]
  have power : (p:ℝ)^(2*c) = exp ((2*c:ℝ)*log p) := by
    calc
      _ = (exp (log (p:ℝ)))^(2*c) := by rw [exp_log pp]
      _ = _ := by rw [←exp_nat_mul];push_cast;rfl
  apply tail.trans
  calc
    (p:ℝ)^(2*c)*exp (-(exp (-(c:ℝ)-1)^2/(32*c^2))*k) =
      exp ((2*c:ℝ)*log p-(exp (-(c:ℝ)-1)^2/(32*c^2))*k) := by
        rw [power,←exp_add]
        congr 1
        ring
    _ ≤ exp (-log k) := by
      apply exp_le_exp.mpr
      rw [div_mul_eq_mul_div]
      linarith only [initial,loss]
    _ = _ := by simp [exp_neg,exp_log kk,one_div]

#print axioms sqrt_log_cap
#print axioms few_images

end Green39FewImages
