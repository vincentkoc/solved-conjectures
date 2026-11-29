import ThetaEndpointNestedProgression
import ThetaOccupancyScales
import ThetaUniformPrimeClasses

/-! Endpoint lengths cover every large square-root logarithmic budget within a factor four. -/
namespace Arxiv.«2501.03234».ThetaWaveHeightScales
open Filter Real ThetaEndpointNestedProgression ThetaEndpointPrimeWindow ThetaSquarefreeEndpoint
open ThetaOccupancyScales
noncomputable section

theorem log_length_succ (a : ℕ) : log (length (a+1):ℝ) ≤ 4*log (length a:ℝ) := by
  let t := steps a
  let u := side a
  have ht : 0<t := Nat.two_pow_pos _
  have hU : 4≤u := by
    change 4≤32*(a+1)*t
    nlinarith only [Nat.mul_le_mul_left (32*(a+1)) (show 1≤t from ht)]
  have hu : (0:ℝ)<u := by exact_mod_cast (show 0<u by omega)
  have hu' : (0:ℝ)<side (a+1) := by exact_mod_cast side_pos _
  have hstep : steps (a+1)=2*t := by simp [steps,t,pow_succ,mul_comm]
  have hside : side (a+1) ≤ 4*u := by
    change 32*(a+1+1)*steps (a+1)≤4*(32*(a+1)*t)
    rw [hstep]
    nlinarith only [Nat.zero_le (a*t)]
  have h := log_le_log hu' (show (side (a+1):ℝ)≤4*u by exact_mod_cast hside)
  rw [log_mul (by norm_num) hu.ne'] at h
  have hl := log_le_log (by norm_num : (0:ℝ)<4) (show (4:ℝ)≤u by exact_mod_cast hU)
  have hlog (k : ℕ) : log (length k:ℝ)=2*(steps k:ℝ)*log (side k:ℝ) := by
    simp [length,radius,log_pow];ring
  rw [hlog,hlog,hstep]
  push_cast
  change 2*(2*(t:ℝ))*log (side (a+1):ℝ)≤4*(2*(t:ℝ)*log (u:ℝ))
  nlinarith only [mul_le_mul_of_nonneg_left (show log (side (a+1):ℝ)≤2*log (u:ℝ) by linarith) (Nat.cast_nonneg (α:=ℝ) t)]

theorem coverage (J : ℕ) : ∀ᶠ X : ℕ in atTop,∃ b≥J,
    16384*(log (length b:ℝ))^2≤ saving X ∧ saving X<262144*(log (length b:ℝ))^2 := by
  classical
  have grow : Tendsto (fun a => log (length a:ℝ)) atTop atTop := by
    apply tendsto_log_atTop.comp
    apply tendsto_natCast_atTop_atTop.comp
    apply tendsto_atTop_mono (f:=fun a : ℕ => a) _ tendsto_id
    intro a
    have h : steps a ≤ side a := by unfold side;nlinarith only [Nat.mul_le_mul_right (steps a) (show 1≤32*(a+1) by omega)]
    exact (Nat.lt_two_pow_self (n:=a)).le.trans ((h.trans (Nat.le_self_pow (Nat.two_pow_pos a).ne' _)).trans (Nat.le_self_pow (by decide : 2≠0) _))
  let scale (a : ℕ) := 16384*(log (length a:ℝ))^2
  have hpos (a : ℕ) : 0≤log (length a:ℝ) := log_nonneg (by exact_mod_cast length_pos a)
  have hmono : Monotone scale := fun i j hij => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hpos i) (log_le_log (by exact_mod_cast length_pos i) (by exact_mod_cast length_mono hij)) 2) (by norm_num)
  filter_upwards [ThetaUniformPrimeClasses.saving_tendsto.eventually_ge_atTop (scale J)] with X hJ
  have ex : ∃ a : ℕ,saving X < scale a := by
    obtain ⟨a,ha⟩ := (grow.eventually_gt_atTop (max 1 (saving X))).exists
    have h₁ := (le_max_left 1 (saving X)).trans_lt ha
    have h₂ := (le_max_right 1 (saving X)).trans_lt ha
    dsimp only [scale]
    exact ⟨a,by nlinarith only [h₁,h₂,sq_nonneg (log (length a:ℝ)-1)]⟩
  let n := Nat.find ex
  have hn : saving X < scale n := Nat.find_spec ex
  have hjn : J<n := by by_contra! h;exact hn.not_ge ((hmono h).trans hJ)
  let b := n-1
  have hsucc : b+1=n := by dsimp only [b];omega
  have hprev : scale b≤ saving X := le_of_not_gt (Nat.find_min ex (show b<n by omega))
  refine ⟨b,by omega,hprev,?_⟩
  rw [←hsucc] at hn
  have hsq := pow_le_pow_left₀ (hpos (b+1)) (log_length_succ b) 2
  change saving X < 16384*(log (length (b+1):ℝ))^2 at hn
  nlinarith only [hn,hsq]

#print axioms log_length_succ
#print axioms coverage
end
end Arxiv.«2501.03234».ThetaWaveHeightScales
