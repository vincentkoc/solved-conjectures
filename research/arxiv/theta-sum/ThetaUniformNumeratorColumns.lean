import ThetaNumeratorColumnScale
import ThetaBourgainGaraev

/-! Bourgain–Garaev initial sums bound each clipped theta column uniformly in the numerator. -/
namespace Arxiv.«2501.03234».ThetaUniformNumeratorColumns
open Finset Real Filter ThetaNumeratorColumnAggregate ThetaBourgainGaraev
noncomputable section

def cost (p : ℕ) := (log (p:ℝ))^(2/3:ℝ)*(log (log (p:ℝ)))^(8/3:ℝ)

private lemma twice_le_exp (t : ℕ) : 2*t ≤ 2^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rcases t with _|t
    · decide
    rw [pow_succ]
    omega

theorem original (estimate : InitialSumEstimate) :
    ∃ A : ℝ,0<A ∧ ∀ᶠ p : ℕ in atTop,∀ [Fact p.Prime],p%2=1 →
      ∀ k<p/2,∀ lo : ℕ,0<lo → |column p k lo|≤A*cost p := by
  obtain ⟨c,hc,hest⟩ := estimate
  have hc₀ : 0<c := by linarith
  refine ⟨1032*(5*c)^(2/3:ℝ),by positivity,?_⟩
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hest,hlog.eventually_ge_atTop 1,(tendsto_log_atTop.comp hlog).eventually_ge_atTop 1,
    eventually_ge_atTop (4:ℕ)] with p he hu hv hp₄
  intro inst ho k hk lo hlo
  let u := log (p:ℝ)
  let v := log u
  let t := Nat.log 2 p
  change 1≤u at hu
  change 1≤v at hv
  have hu₀ : 0<u := by linarith
  have hv₀ : 0<v := by linarith
  have ht : 2≤t := (Nat.le_log_iff_pow_le (by decide : 1<2) (by omega : p≠0)).2 hp₄
  have htv : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have hpower := Nat.pow_log_le_self 2 (by omega : p≠0)
  have hlogt := log_le_log (show 0<(2:ℝ)^t by positivity) (show (2:ℝ)^t≤p by exact_mod_cast hpower)
  rw [log_pow] at hlogt
  have htu : (t:ℝ)≤2*u := by
    have hh := mul_le_mul_of_nonneg_left (show (1:ℝ)/2≤log 2 by linarith [log_two_gt_d9]) htv.le
    change (t:ℝ)*log 2≤u at hlogt
    linarith
  have hht : (harmonic t:ℝ)+2≤5*v := by
    have h := log_le_log htv htu
    rw [log_mul (by norm_num) hu₀.ne'] at h
    change log (t:ℝ) ≤ log 2+v at h
    linarith [harmonic_le_one_add_log t, log_two_lt_d9]
  have hK : 1≤c*u*v^3 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hc hu) (one_le_pow₀ hv)
  have he₂ := Nat.lt_pow_succ_log_self (by decide : 1<2) p
  change p<2^(t+1) at he₂
  rw [pow_succ] at he₂
  have hle := (twice_le_exp t).trans hpower
  apply (ThetaNumeratorColumnScale.finite (p:=p) hK he ho ht (by omega) (by omega) hk hlo).trans
  have hh₀ : 0≤(harmonic t:ℝ) := by unfold harmonic;positivity
  have hB : ((harmonic t:ℝ)+2)*(c*u*v^3)≤(5*c)*u*v^4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hht (show 0≤c*u*v^3 by positivity)]
  calc _ ≤ 1032*((5*c)*u*v^4)^(2/3:ℝ) := by
           apply mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hB (by norm_num)) (by norm_num)
       _ = _ := by
         change _ = 1032*(5*c)^(2/3:ℝ)*(u^(2/3:ℝ)*v^(8/3:ℝ))
         rw [mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) hu₀.le]
         have hvp : (v^4)^(2/3:ℝ)=v^(8/3:ℝ) := by
           rw [←rpow_natCast v 4,←rpow_mul hv₀.le];norm_num
         rw [hvp];ring

#print axioms original
end
end Arxiv.«2501.03234».ThetaUniformNumeratorColumns
