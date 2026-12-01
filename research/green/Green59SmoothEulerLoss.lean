import Green59WeightedPrimeRootMass

/-! Logarithmic Rankin-product bounds for a moving exponent near one half. -/
namespace Green59SmoothEulerLoss
open Finset Real Green59WeightedPrimeRootMass

theorem logarithm {t v : ℝ} (tv : t ≤ v) (small : v < 1) :
    -log (1-t) ≤ t+t^2/(1-v) := by
  have tp : 0 < 1-t := by linarith
  have vp : 0 < 1-v := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr tp)
  rw [log_inv] at h
  apply h.trans
  calc (1-t)⁻¹-1 = t+t^2/(1-t) := by field_simp; ring
       _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg t) vp (by linarith)) _

theorem shifted_weight {p Y B : ℝ} (pp : 0 < p) (py : p ≤ Y) (yp : 1 < Y) (bp : 0 ≤ B) :
    p^(-(1/2-B/log Y)) ≤ exp B/sqrt p := by
  rw [le_div_iff₀ (sqrt_pos.mpr pp),sqrt_eq_rpow,← rpow_add pp,
    show -(1/2-B/log Y)+(1/2)=B/log Y by ring,rpow_def_of_pos pp]
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right (log_le_log pp py) bp
  rw [← mul_div_assoc,div_le_iff₀ (log_pos yp)]
  linarith only [h]

theorem reciprocal_primes (n : ℕ) :
    ∑ p ∈ n.primesLE, 1/(p:ℝ) ≤ 1+log n := by
  rw [prime_range]
  apply le_trans _ (harmonic_le_one_add_log n)
  simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  apply sum_le_sum
  intro i _
  split_ifs <;> simp [one_div]
  positivity

noncomputable def cap : ℝ := (2:ℝ)^(-(1/4:ℝ))

theorem cap_lt : cap < 1 :=
  rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem finite {Y B s : ℝ} (yp : 1 < Y) (bp : 0 ≤ B) (eqn : s=1/2-B/log Y)
    (sp : 1/4 ≤ s) {n : ℕ} (ny : (n:ℝ) ≤ Y) :
    ∑ p ∈ n.primesLE, -log (1-(p:ℝ)^(-s)) ≤
      exp B*(∑ p ∈ n.primesLE, 1/sqrt p) + (exp B)^2/(1-cap)*(1+log n) := by
  let A := (exp B)^2/(1-cap)
  have ap : 0 ≤ A := div_nonneg (sq_nonneg _) (sub_nonneg.mpr cap_lt.le)
  have each (p : ℕ) (hp : p∈n.primesLE) :
      -log (1-(p:ℝ)^(-s)) ≤ exp B*(1/sqrt p)+A*(1/(p:ℝ)) := by
    have two : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have pp : 0 < (p:ℝ) := by linarith
    have pc : (p:ℝ)^(-s) ≤ cap := calc
      _ ≤ (p:ℝ)^(-(1/4:ℝ)) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ _ := rpow_le_rpow_of_nonpos (by norm_num) two (by norm_num)
    have py : (p:ℝ) ≤ Y := le_trans (by exact_mod_cast Nat.le_of_mem_primesLE hp) ny
    have sh := shifted_weight (B:=B) pp py yp bp
    rw [← eqn] at sh
    have sq := pow_le_pow_left₀ (rpow_nonneg pp.le (-s)) sh 2
    rw [div_pow,sq_sqrt pp.le] at sq
    have b := add_le_add sh (div_le_div_of_nonneg_right sq (sub_nonneg.mpr cap_lt.le))
    apply (logarithm pc cap_lt).trans (b.trans_eq ?_)
    dsimp [A]
    ring
  have h := sum_le_sum each
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (reciprocal_primes n) ap))

#print axioms Green59SmoothEulerLoss.logarithm
#print axioms Green59SmoothEulerLoss.shifted_weight
#print axioms Green59SmoothEulerLoss.reciprocal_primes
#print axioms Green59SmoothEulerLoss.cap
#print axioms Green59SmoothEulerLoss.cap_lt
#print axioms Green59SmoothEulerLoss.finite
end Green59SmoothEulerLoss
