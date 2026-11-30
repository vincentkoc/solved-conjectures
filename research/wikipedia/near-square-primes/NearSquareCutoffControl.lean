import NearSquareFinitePrimitiveCount
import Mathlib.NumberTheory.Chebyshev

/-! Cutoffs of size o(N log N) cost o(N) primes in the finite root-count remainder. -/
namespace PrimesAndPerfectSquares.PrimitiveFactors
open Real Filter Asymptotics
open scoped Topology

def SmallCutoff (K : ℕ → ℕ) : Prop :=
  (fun N : ℕ => (K N:ℝ)) =o[atTop] (fun N : ℕ => (N:ℝ)*log N)

theorem cutoff_control {K : ℕ → ℕ} (small : SmallCutoff K) (lower : ∀ᶠ N in atTop, N ≤ K N)
    {δ : ℝ} (pos : 0<δ) : ∀ᶠ N : ℕ in atTop,
      (K N).primeCounting ≤ δ*N ∧ log (K N) ≤ (1+δ)*log N ∧
      ∀ A : ℕ, A+N ≤ K N → log (nearValue (A+N)) ≤ (2+3*δ)*log N := by
  have logN := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have loglog := (Real.isLittleO_log_id_atTop.comp_tendsto logN).bound pos
  let C := log 4 + 1
  have cp : 0<C := by dsimp [C]; positivity
  have ktop : Tendsto (fun N : ℕ => (K N:ℝ)) atTop atTop :=
    tendsto_atTop_mono' _ (lower.mono fun N h => Nat.cast_le.mpr h) tendsto_natCast_atTop_atTop
  have prime := ktop.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  filter_upwards [lower,small.bound (by norm_num : (0:ℝ)<1),small.bound (div_pos pos cp),
    loglog,prime,eventually_ge_atTop (2:ℕ),logN.eventually_ge_atTop (log 2/δ)] with
      N hlow hsmall hcut hlog hprime hN hconst
  have n₂ : (2:ℝ) ≤ N := by exact_mod_cast hN
  have np : 0<(N:ℝ) := by linarith
  have nl : 0<log (N:ℝ) := log_pos (by linarith)
  have kr : (N:ℝ) ≤ K N := Nat.cast_le.mpr hlow
  have kp : 0<(K N:ℝ) := np.trans_le kr
  have kl : log (N:ℝ) ≤ log (K N) := log_le_log np kr
  have kd : (K N:ℝ) ≤ (N:ℝ)*log N := by
    simpa [Real.norm_eq_abs,abs_of_pos nl] using hsmall
  have budget : (K N:ℝ) ≤ (δ/C)*((N:ℝ)*log N) := by
    simpa [Real.norm_eq_abs,abs_of_pos nl] using hcut
  have hl : log (log (N:ℝ)) ≤ δ*log N := by
    change ‖log (log (N:ℝ))‖ ≤ δ*‖log (N:ℝ)‖ at hlog
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos nl] at hlog
    exact (le_abs_self _).trans hlog
  have ku : log (K N) ≤ (1+δ)*log N := by
    have h := log_le_log kp kd
    rw [log_mul np.ne' nl.ne'] at h
    linarith
  simp only [Nat.floor_natCast] at hprime
  have counted : ((K N).primeCounting:ℝ) ≤ δ*N := by
    apply hprime.trans
    apply (div_le_iff₀ (nl.trans_le kl)).mpr
    have scale := mul_le_mul_of_nonneg_left budget cp.le
    have eq : C*((δ/C)*((N:ℝ)*log N))=δ*N*log N := by field_simp
    have more := mul_le_mul_of_nonneg_left kl (mul_nonneg pos.le np.le)
    change C*(K N:ℝ) ≤ δ*N*log (K N)
    linarith
  refine ⟨counted,ku,fun A bound => ?_⟩
  have l : (nearValue (A+N):ℝ) ≤ 2*(K N:ℝ)^2 := by
    have sq := Nat.pow_le_pow_left bound 2
    have cast : ((A+N:ℕ):ℝ)^2 ≤ (K N:ℝ)^2 := by exact_mod_cast sq
    unfold nearValue
    push_cast at *
    nlinarith [sq_nonneg ((K N:ℝ)-1)]
  have le := log_le_log (show 0<(nearValue (A+N):ℝ) by simp [nearValue]; positivity) l
  rw [log_mul (by norm_num) (pow_ne_zero 2 kp.ne'),log_pow] at le
  have hb := (div_le_iff₀ pos).mp hconst
  change log 2 ≤ log (N:ℝ)*δ at hb
  push_cast at le
  linarith only [le,ku,hb]

#print axioms PrimesAndPerfectSquares.PrimitiveFactors.cutoff_control

end PrimesAndPerfectSquares.PrimitiveFactors
