import Green45MovedTailCapacity

/-! # Uniform terminal-interval capacity on the prime-counting scale -/

namespace Green45RoughSieveEnvelope

open Finset Real Filter Green45MovedTailCapacity
open scoped Topology

theorem uniform_tail : ∃ U : ℝ, 0 < U ∧ ∀ᶠ N : ℕ in atTop,
    ∀ Y : ℕ, Y ≤ N → N ≤ Y^2 →
      (∑ p ∈ tail Y N, (((N/p:ℕ):ℝ)+1))*log N ≤ U*N*(2+log ((N:ℝ)/Y)) := by
  let L := log 4 + 1
  have lp : 0 < L := by dsimp [L]; positivity
  have envelope := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  obtain ⟨T,above⟩ := eventually_atTop.mp envelope
  refine ⟨2*L,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((T+2)^2)] with N big Y yn ysq
  have ty : T+2 ≤ Y := by
    by_contra! small
    nlinarith only [big,ysq,Nat.pow_lt_pow_left small (by decide : 2 ≠ 0)]
  have yr : (1:ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
  have nr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have ln := log_pos nr
  have logs := log_le_log (by linarith : (0:ℝ)<N) (by exact_mod_cast ysq : (N:ℝ) ≤ Y^2)
  rw [log_pow] at logs
  norm_num only [Nat.cast_ofNat] at logs
  have env (n : ℕ) (low : Y ≤ n) (_high : n ≤ N) : (n.primeCounting:ℝ) ≤ (2*L/log N)*n := by
    have nth := above n (by omega)
    have base : (n.primeCounting:ℝ) ≤ L*n/log n := by simpa [L] using nth
    have nn : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have nlog := log_pos nn
    have widen := log_le_log (by linarith : (0:ℝ)<Y) (by exact_mod_cast low : (Y:ℝ)≤n)
    have h := (le_div_iff₀ nlog).mp base
    rw [div_mul_eq_mul_div,le_div_iff₀ ln]
    have red := mul_le_mul_of_nonneg_left (show log N ≤ 2*log n by linarith) (Nat.cast_nonneg (α:=ℝ) n.primeCounting)
    linarith
  have result := tail_bound (by omega : 0 < Y) yn (by positivity : 0 ≤ 2*L/log N) env
  calc
    _ ≤ (2*L/log N*N*(2+log ((N:ℝ)/Y)))*log N := mul_le_mul_of_nonneg_right result ln.le
    _ = _ := by field_simp

end Green45RoughSieveEnvelope

#print axioms Green45RoughSieveEnvelope.uniform_tail
