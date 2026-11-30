import Green51DyadicBudgetEnvelope
import Green53LogRadiusLimits

/-! # The relative size of the finite logarithmic overhead -/

open scoped Pointwise

open Filter Topology Green53GrowingRadiusCodimension
namespace Green51BirthdayFlatBound
open scoped Classical

theorem log_grows : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.2
  intro s
  filter_upwards [eventually_ge_atTop (2^s),eventually_ge_atTop 1] with n h hn
  exact (Nat.le_log_iff_pow_le (by decide) (by omega)).2 h

theorem next_log_le (s : ℕ) : Nat.log 2 (s+1)≤bit_length s := by
  have h : s+1≤2^(Nat.log 2 s+1) := Nat.lt_pow_succ_log_self (by decide) s
  simpa [Nat.log_pow,bit_length] using Nat.log_mono_right (b:=2) h

theorem secondary_ratio : Tendsto (fun n : ℕ =>
    (4*(Nat.log 2 (Nat.log 2 n+1):ℝ)+36)/(Nat.log 2 n:ℝ)) atTop (𝓝 0) := by
  have low : Tendsto (fun s : ℕ => (4*(Nat.log 2 (s+1):ℝ)+36)/s) atTop (𝓝 0) := by
    have inv : Tendsto (fun s : ℕ => (1:ℝ)/s) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have hi := (relative_bits.const_mul 4).add (inv.const_mul 36)
    simp only [mul_zero,add_zero] at hi
    apply squeeze_zero (fun s => by positivity) _ hi
    intro s
    have inc : (Nat.log 2 (s+1):ℝ) ≤ bit_length s := by exact_mod_cast next_log_le s
    simp only [add_div,mul_div_assoc,mul_one_div]
    gcongr
  exact low.comp log_grows

theorem overhead_eventually {ε : ℝ} (hε : 0<ε) : ∀ᶠ n : ℕ in atTop,
    (overhead n:ℝ)+1≤(4+ε)*(Nat.log 2 n:ℝ) := by
  filter_upwards [secondary_ratio.eventually_lt_const hε,log_grows.eventually_ge_atTop 1] with n small hn
  have hp : (0:ℝ)<Nat.log 2 n := by exact_mod_cast (by omega : 0<Nat.log 2 n)
  have lt := (div_lt_iff₀ hp).1 small
  unfold overhead
  push_cast
  linarith

end Green51BirthdayFlatBound

#print axioms Green51BirthdayFlatBound.log_grows
#print axioms Green51BirthdayFlatBound.next_log_le
#print axioms Green51BirthdayFlatBound.secondary_ratio
#print axioms Green51BirthdayFlatBound.overhead_eventually
