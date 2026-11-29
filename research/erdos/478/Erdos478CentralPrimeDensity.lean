import Erdos478CentralAdaptiveCutoff

/-! # Ordinary density of the exceptional primes for an arbitrary divergent schedule -/
namespace Erdos478.CentralWindows
open Finset
open scoped Classical
noncomputable section
open Real Filter Topology

def exceptions (j : ℕ) (B : ℕ → ℕ) (X : ℕ) := (Nat.primesLE X).filter (bad j B)

theorem high_charge {j X p : ℕ} {B : ℕ → ℕ} (le : p≤X) (high : sqrt (X:ℝ)≤p)
    (prime : p.Prime) (badp : bad j B p) :
    let b := LogFarey.tailLevel B X
    let N := cap j b X
    1≤((b:ℝ)*(N:ℝ)^j)*totalMass p N := by
  let _ : Fact p.Prime := ⟨prime⟩
  obtain ⟨H,hh,fit,adm,hit⟩ := badp
  have odd := prime.eq_two_or_odd.resolve_left (fun z => by subst p;norm_num [middle] at fit;omega)
  have hN := depth_to_cap le high fit adm
  have hpos : (0:ℝ)<H := Nat.cast_pos.mpr (by omega)
  have one : 1≤((LogFarey.tailLevel B p:ℝ)*(H:ℝ)^j)*((loss p H:ℝ)/H) := by
    rw [←mul_div_assoc,le_div_iff₀ hpos,one_mul]
    exact hit
  apply one.trans
  exact mul_le_mul (mul_le_mul (Nat.cast_le.mpr (tail_mono B le)) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hN) _) (by positivity) (by positivity))
    (relative_loss odd hh fit hN) (by positivity) (by positivity)

theorem high_budget (j X : ℕ) (B : ℕ → ℕ) (bb : 0<LogFarey.tailLevel B X) (big : 1<X) :
    (((exceptions j B X).filter fun p : ℕ => sqrt (X:ℝ)≤p).card:ℝ)*log (sqrt X)≤225*X/(LogFarey.tailLevel B X:ℝ) := by
  let b := LogFarey.tailLevel B X
  let N := cap j b X
  let W := (b:ℝ)*(N:ℝ)^j
  let S := (exceptions j B X).filter fun p : ℕ => sqrt (X:ℝ)≤p
  have each (p : ℕ) (mem : p∈S) : log (sqrt X)≤W*(totalMass p N*log p) := by
    obtain ⟨h,high⟩ := mem_filter.mp mem
    obtain ⟨h,fail⟩ := mem_filter.mp h
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp h
    have t : 1≤W*totalMass p N := high_charge le high prime fail
    have mono := log_le_log (sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0<X))) high
    have lp : 0≤log (p:ℝ) := log_nonneg (by exact_mod_cast prime.one_le)
    linarith only [mono,mul_le_mul_of_nonneg_right t lp]
  have sum := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,←mul_sum] at sum
  have ww : 0≤W := by dsimp [W];positivity
  apply (sum.trans (mul_le_mul_of_nonneg_left (total_budget S N) ww)).trans
  apply (le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast bb)).mpr
  have bound := cap_le_budget j b X
  change (b:ℝ)^2*(N:ℝ)^(j+2)*EndWindows.logDepth N≤X at bound
  rw [pow_add] at bound
  dsimp only [W]
  nlinarith only [bound]

theorem exceptional_density (j : ℕ) {B : ℕ → ℕ} (grow : Tendsto B atTop atTop) :
    Tendsto (fun X : ℕ => ((exceptions j B X).card:ℝ)/X.primeCounting) atTop (𝓝 0) := by
  apply PrimeSpacing.density_zero_of_count (W:=fun X : ℕ => 225*X/(LogFarey.tailLevel B X:ℝ))
  · filter_upwards [eventually_ge_atTop 2,(LogFarey.tail_level_grows grow).eventually_ge_atTop 1] with X big bb
    exact PrimeSpacing.count_from_high (by omega) _ (high_budget j X B bb (by omega))
  · have tail := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (LogFarey.tail_level_grows grow)
    have lim : Tendsto (fun X : ℕ => 225/(LogFarey.tailLevel B X:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tail
    apply lim.congr'
    filter_upwards [eventually_ge_atTop 1] with X h
    have nz : (X:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_eq_mul_inv, mul_assoc, mul_comm,nz]

#print axioms high_budget
#print axioms exceptional_density
end
end Erdos478.CentralWindows
