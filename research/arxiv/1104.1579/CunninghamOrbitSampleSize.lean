import CunninghamAllFactorCount
import CunninghamPrivateFactorScales

/-! Height control for orbit terms over an eighth-root sieve window. -/
namespace CunninghamChain.PrivateFactors
open Finset Filter Real Topology Asymptotics
noncomputable section

theorem sample_size (H : ℕ→ℕ) (slow : (fun x => (H x:ℝ)) =o[atTop] loglogN) :
    ∀ᶠ x : ℕ in atTop, 1 < sampleCut x ∧ ∀ p∈x.primesLE, ∀ b : Bool, ∀ i≤H x,
      site b p i ≤ sampleCut x ^ 48 := by
  have top : Tendsto sampleCut atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [top.eventually_ge_atTop 2,slow.bound zero_lt_one,
    loglog_top.eventually_ge_atTop 1,eventually_ge_atTop 2] with x hy sm hl hx
  have xp : 1<(x:ℝ) := by exact_mod_cast (show 1<x by omega)
  have small : (H x:ℝ)≤loglogN x := by
    simpa [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤loglogN x)] using sm
  have ht : (2:ℕ)^(H x)≤x := by
    have lg : log (2^(H x):ℝ) ≤ log (x:ℝ) := by
      rw [log_pow]
      calc
        _ ≤ (H x:ℝ)*1 := by gcongr; linarith [log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
        _ ≤ loglogN x := by simpa using small
        _ ≤ _ := (log_le_sub_one_of_pos (log_pos xp)).trans (by linarith)
    exact_mod_cast (log_le_log_iff (by positivity) (by linarith : 0<(x:ℝ))).mp lg
  have floor := Nat.lt_floor_add_one ((x:ℝ)^(1/8:ℝ))
  change _ < ((sampleCut x:ℕ):ℝ)+1 at floor
  have power : ((x:ℝ)^(1/8:ℝ))^8=(x:ℝ) := by rw [←rpow_mul_natCast (by positivity)];norm_num
  have bound : x ≤ (sampleCut x+1)^8 := by
    have h := pow_le_pow_left₀ (rpow_nonneg (by positivity) _) floor.le 8
    rw [power] at h; exact_mod_cast h
  have size : x ≤ sampleCut x^16 := by
    apply bound.trans
    rw [show 16=2*8 by decide,pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.sub_add_cancel hy] : sampleCut x+1 ≤ sampleCut x^2) _
  refine ⟨by omega,?_⟩
  intro p hp b i ih
  obtain ⟨px,pr⟩ := Nat.mem_primesLE.mp hp
  have sl : 2^i≤x := (Nat.pow_le_pow_right (by decide) ih).trans ht
  have affine : site b p i≤2^i*(p+1) := by
    have eq := term_affine b pr.pos i
    have one : 1≤(2:ℤ)^i := one_le_pow₀ (by decide)
    change (site b p i:ℤ)=_ at eq
    have up : (site b p i:ℤ)≤(2:ℤ)^i*(p+1) := by cases b <;> simp [intercept] at eq <;> linarith
    exact_mod_cast up
  calc
    _ ≤ 2^i*(p+1) := affine
    _ ≤ x*x^2 := Nat.mul_le_mul sl (by nlinarith [Nat.sub_add_cancel hx])
    _ = x^3 := by ring
    _ ≤ (sampleCut x^16)^3 := Nat.pow_le_pow_left size _
    _ = _ := by ring

#print axioms sample_size
end
end CunninghamChain.PrivateFactors
