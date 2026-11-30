import Mathlib

/-! A real-power cutoff giving an integer sieve level for every modulus below the square-root boundary. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Filter Real
open scoped Topology

noncomputable def subcriticalLevel (ε : ℝ) (X : ℕ) : ℕ := ⌊(X:ℝ)^(ε/16)⌋₊

theorem subcritical_level_facts {ε : ℝ} (positive : 0<ε) :
    ∀ᶠ X : ℕ in atTop, let z := subcriticalLevel ε X
      10≤z ∧ X≤2^z ∧ (ε/16)*log X≤log ((z:ℝ)+1) ∧
      ∀ M : ℕ, (M:ℝ)≤(X:ℝ)^(1/2-ε) → M*z^16≤Nat.sqrt X := by
  let δ := ε/16
  have dp : 0<δ := by dsimp [δ];positivity
  have grow := (tendsto_rpow_atTop dp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have loglim := (isLittleO_log_rpow_atTop dp).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have two : 0<log 2 := log_pos (by norm_num)
  filter_upwards [grow.eventually_ge_atTop 11,loglim.eventually_lt_const (show 0<log 2/2 by positivity),
    eventually_ge_atTop (1:ℕ)] with X size small xp
  let z := subcriticalLevel ε X
  change 11≤(X:ℝ)^δ at size
  change log (X:ℝ)/(X:ℝ)^δ<log 2/2 at small
  have xpos : (0:ℝ)<X := by exact_mod_cast xp
  have yp := rpow_pos_of_pos xpos δ
  have floorlo : (z:ℝ)≤(X:ℝ)^δ := Nat.floor_le yp.le
  have floorhi : (X:ℝ)^δ<(z:ℝ)+1 := Nat.lt_floor_add_one _
  have ten : 10≤z := by exact_mod_cast (show (10:ℝ)≤z by linarith)
  have hlog : log (X:ℝ) ≤ (z:ℝ)*log 2 := by
    have near : (X:ℝ)^δ≤2*z := by linarith
    nlinarith only [(div_lt_iff₀ yp).mp small,mul_le_mul_of_nonneg_right near two.le]
  have binary : X≤2^z := by
    have power : log (X:ℝ)≤log ((2:ℝ)^z) := by rwa [log_pow]
    exact_mod_cast (log_le_log_iff xpos (by positivity)).mp power
  have logbound := log_le_log yp floorhi.le
  rw [log_rpow xpos] at logbound
  refine ⟨ten,binary,logbound,?_⟩
  intro M mq
  have zp := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) z) floorlo 16
  have lift : (M:ℝ)*(z:ℝ)^16 ≤ (X:ℝ)^(1/2:ℝ) := by
    apply (mul_le_mul mq zp (by positivity) (by positivity)).trans_eq
    rw [←rpow_natCast ((X:ℝ)^δ) 16,←rpow_mul xpos.le,←rpow_add xpos]
    congr 1
    dsimp [δ]
    ring
  apply Nat.le_sqrt'.mpr
  have sq := pow_le_pow_left₀ (show 0≤(M:ℝ)*(z:ℝ)^16 by positivity) lift 2
  rw [←sqrt_eq_rpow,sq_sqrt xpos.le] at sq
  exact_mod_cast sq

#print axioms subcritical_level_facts
end Arxiv.«2211.10788».PrimeRotation
