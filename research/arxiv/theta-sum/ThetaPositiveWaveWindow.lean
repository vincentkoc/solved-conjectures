import ThetaPositiveWaveProgressions
import ThetaLeastSlopePrime

/-! Quantitative simultaneous waves at primes where the original theta sum is close to its main term. -/
namespace Arxiv.«2501.03234».ThetaPositiveWaveWindow
open Filter Real Finset ThetaEndpointNestedProgression ThetaPositiveWaveProgressions ThetaEndpointPrimeWindow
open ThetaUniformPrimeClasses
noncomputable section

theorem small_relative {A : ℝ} (hA : 0 < A) : ∀ᶠ p : ℕ in atTop,p.Prime →
    |(S p:ℝ)/p-log p/2| < A*(1+log (log p))^2 → (p:ℝ)*log p/4<(S p:ℝ) := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have H := hl.eventually ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).bound
    (show 0<1/(16*A) by positivity))
  filter_upwards [H,(tendsto_log_atTop.comp hl).eventually_ge_atTop 1] with p h hw
  intro hp hs
  let L := log (p:ℝ)
  let u := log L
  change 1 ≤ u at hw
  change ‖u^(2:ℝ)‖≤1/(16*A)*‖L^(1:ℝ)‖ at h
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hL : 0 < L := log_pos (by exact_mod_cast hp.one_lt)
  rw [rpow_two,rpow_one,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg hL.le,one_div_mul_eq_div] at h
  rw [le_div_iff₀ (by positivity)] at h
  change |(S p:ℝ)/p-L/2| < A*(1+u)^2 at hs
  have he : A*(1+u)^2 ≤ L/4 := by
    nlinarith only [h,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0≤1+u by linarith)
      (show 1+u≤2*u by linarith) 2) hA.le]
  have hlow : L/4<(S p:ℝ)/p := by linarith only [(abs_lt.mp hs).1,he]
  linarith only [(lt_div_iff₀ hp').mp hlow]

theorem window (H : Maynard) : ∃ A : ℝ,0 < A ∧ ∃ a₀ : ℕ,∀ᶠ b : ℕ in atTop,∃ p : ℕ,
    p.Prime ∧ pattern a₀ b p ∧ (p:ℝ)*log p/4<(S p:ℝ) ∧
    |(S p:ℝ)/p-log p/2| < A*(1+log (log p))^2 ∧
    let v := log (length b:ℝ)
    32*v^2 ≤ log p ∧ log p≤(2:ℝ)^50*v^2*(1+log v) := by
  obtain ⟨J,hJ⟩ := alignment
  obtain ⟨A,hA,hgood⟩ := ThetaLeastSlopePrime.centered H
  obtain ⟨M,hM⟩ := eventually_atTop.mp hgood
  obtain ⟨P,hP⟩ := eventually_atTop.mp (small_relative hA)
  refine ⟨A,hA,J,?_⟩
  filter_upwards [logs,eventually_ge_atTop (max 2 (max J (max P M)))] with b hs hb
  let q := common b
  let v := log (length b:ℝ)
  let u := log (q:ℝ)
  have hge := index_le b
  change b+1 ≤ q at hge
  have hM' : M ≤ q := by omega
  have hq : 1 < q := by omega
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨p,hp,hres,hcenter,hmax⟩ := hM q hM' 1 hq (Nat.coprime_one_left _)
  have hc : p ≡ 1 [MOD q] := by change p%q=1%q;rw [hres,Nat.mod_eq_of_lt hq]
  have hd := (Nat.modEq_iff_dvd' hp.one_le).mp hc.symm
  have hqp := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le;omega) hd
  have hqple : q ≤ p := by omega
  have hqp' : (q:ℝ) ≤ p := by exact_mod_cast hqple
  have hsign := hP p (by omega) hp hcenter
  obtain ⟨hv,hlo,hhi⟩ := hs
  change 1 ≤ v at hv
  change 32*v^2 ≤ u at hlo
  change u≤16384*v^2 at hhi
  have hlogq : u ≤ log p := log_le_log hq' hqp'
  refine ⟨p,hp,hJ b (by omega) p hp hc,hsign,hcenter,hlo.trans hlogq,?_⟩
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h := log_le_log hp' hmax
  rw [log_rpow hq'] at h
  change log (p:ℝ)≤4294967296*(1+log u)*u at h
  have hu₀ : 0 < u := log_pos (by exact_mod_cast hq)
  have hv' : 0 < v := zero_lt_one.trans_le hv
  have hl := log_le_log hu₀ hhi
  rw [log_mul (by norm_num) (pow_ne_zero _ hv'.ne'),log_pow,show (16384:ℝ)=2^14 by norm_num,log_pow] at hl
  have hv₀ := log_nonneg hv
  have h₂ : log 2≤1 := by linarith only [log_two_lt_d9]
  have hh : 1+log u≤16*(1+log v) := by push_cast at hl;linarith
  have hg := mul_le_mul hh hhi hu₀.le (show 0≤16*(1+log v) by linarith)
  change log p≤(2:ℝ)^50*v^2*(1+log v)
  nlinarith only [h,hg]

#print axioms small_relative
#print axioms window
end
end Arxiv.«2501.03234».ThetaPositiveWaveWindow
