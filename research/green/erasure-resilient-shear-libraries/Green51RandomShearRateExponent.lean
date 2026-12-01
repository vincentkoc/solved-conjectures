import Green51TraceBallEntropyRate
import Green51ShearDistanceProbability

/-! # Rate of the expected number of low-weight trace words -/

open scoped Pointwise

open Finset Filter Real
open scoped Topology

namespace Green51ShearErasureCodes

theorem log_form_bounds {s : ℕ} (pos : 0<s) :
    (s:ℝ)*log 2-log 2 ≤ log ((2^s-1:ℕ):ℝ) ∧ log ((2^s-1:ℕ):ℝ) ≤ (s:ℝ)*log 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have p : 0<(2:ℕ)^k := by positivity
  have a : (2:ℕ)^k ≤ 2^(k+1)-1 := by rw [pow_succ];omega
  have b : (2:ℕ)^(k+1)-1 ≤ 2^(k+1) := Nat.sub_le _ _
  have lo := log_le_log (by positivity : 0<(2:ℝ)^k) (show (2:ℝ)^k≤((2^(k+1)-1:ℕ):ℝ) by exact_mod_cast a)
  have hi := log_le_log (lt_of_lt_of_le (by positivity : 0<(2:ℝ)^k) (by exact_mod_cast a)) (show ((2^(k+1)-1:ℕ):ℝ)≤(2:ℝ)^(k+1) by exact_mod_cast b)
  rw [log_pow] at lo hi
  push_cast at *
  constructor <;> linarith

theorem form_rate (s n : ℕ → ℕ) {R : ℝ} (pos : ∀ᶠ i in atTop,0<s i)
    (grow : Tendsto n atTop atTop) (rate : Tendsto (fun i => (s i:ℝ)/n i) atTop (𝓝 R)) :
    Tendsto (fun i => log ((2^(s i)-1:ℕ):ℝ)/(n i:ℝ)) atTop (𝓝 (R*log 2)) := by
  have gn : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have slip : Tendsto (fun i => log 2/(n i:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using gn.inv_tendsto_atTop.const_mul (log 2)
  have main := rate.mul_const (log 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun i => (s i:ℝ)/n i*log 2-log 2/n i)
    (h:=fun i => (s i:ℝ)/n i*log 2)
  · simpa using main.sub slip
  · exact main
  · filter_upwards [pos] with i hi
    have h := div_le_div_of_nonneg_right (log_form_bounds hi).1 (Nat.cast_nonneg (n i) : 0≤(n i:ℝ))
    convert h using 1 <;> ring
  · filter_upwards [pos] with i hi
    have h := div_le_div_of_nonneg_right (log_form_bounds hi).2 (Nat.cast_nonneg (n i) : 0≤(n i:ℝ))
    convert h using 1 <;> ring

theorem log_mean {s : ℕ} (n d : ℕ) (positive : 0<s) :
    log (meanLow s n d) = log ((2^s-1:ℕ):ℝ)+log (volume n d)-n*log 2 := by
  have p : 0<(2^s-1:ℕ) := by have := Nat.one_lt_two_pow (n:=s) positive.ne';omega
  have m : 0 < mass n d := by rw [←mass_cast];exact_mod_cast mass_positive n d
  have b : mass n d=(volume n d:ℝ)/2^n := binomial_mass n d
  have pv : 0<(volume n d:ℝ) := by rw [b] at m;exact (div_pos_iff_of_pos_right (by positivity)).1 m
  rw [meanLow,log_mul (by exact_mod_cast p.ne') m.ne',b,log_div pv.ne' (by positivity),log_pow]
  ring

theorem critical_exponent (s n d : ℕ → ℕ) {R δ : ℝ}
    (pos : ∀ᶠ i in atTop,0<s i) (grow : Tendsto n atTop atTop)
    (interior : ∀ᶠ i in atTop,0<d i ∧ d i<n i ∧ d i≤n i/2)
    (rate : Tendsto (fun i => (s i:ℝ)/n i) atTop (𝓝 R))
    (fraction : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 δ)) :
    Tendsto (fun i => log (meanLow (s i) (n i) (d i))/(n i:ℝ)) atTop (𝓝 ((R-1)*log 2+binEntropy δ)) := by
  have h := ((form_rate s n pos grow rate).add (entropy_rate n d grow interior fraction)).sub (tendsto_const_nhds (x:=log 2))
  rw [show (R-1)*log 2+binEntropy δ = R*log 2+binEntropy δ-log 2 by ring]
  apply h.congr'
  filter_upwards [pos,interior] with i hpos hint
  have hn : (n i:ℝ)≠0 := by exact_mod_cast (hint.1.trans hint.2.1).ne'
  rw [log_mean _ _ hpos,sub_div,add_div]
  simp [mul_div_cancel_left₀ _ hn]

end Green51ShearErasureCodes

#print axioms Green51ShearErasureCodes.log_form_bounds
#print axioms Green51ShearErasureCodes.form_rate
#print axioms Green51ShearErasureCodes.log_mean
#print axioms Green51ShearErasureCodes.critical_exponent
