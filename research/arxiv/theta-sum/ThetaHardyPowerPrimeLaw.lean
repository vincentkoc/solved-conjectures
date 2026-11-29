import ThetaHardyPowerReflection
import ThetaPrimeLaw

/-! Weak prime laws and the exact mean of the full signed Hardy powers. -/
noncomputable section
open Finset Filter Real Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyPowerPrimeLaw
open ThetaHardyPowerFunction ThetaHardyPowerReflection ThetaHardyPowerPeriods
open ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans ThetaPeriodMeans ThetaSignedHardyPower

lemma factorial_period (H : ℕ) (d : ℝ) : OnMod H.factorial (periodic H d) := by
  intro n
  apply sum_congr rfl
  rintro ⟨u,b⟩ hz
  have hb := (ThetaPrimitiveHardyInjection.spec.mp hz).2.1
  exact congrArg (fun a : ℝ => a*ThetaSignedExtremeSpectrum.weight (u,b)^(1+d))
    (onMod_lift (Nat.dvd_factorial hb.1 hb.2) (local_period (u,b)) n)

theorem markIntegrable {d : ℝ} (hd : 0<d) : Integrable (mark d) haar :=
  (continuous_mark hd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
def markL1 {d : ℝ} (hd : 0<d) := (markIntegrable hd).toL1 (mark d)

lemma mean_control {f : ℕ → ℝ} {δ : ℝ} (hδ : 0<δ)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → f p≤δ) :
    ∀ᶠ X : ℕ in atTop, primeMean f X ≤ 2*δ := by
  let g (p : ℕ) := max (f p-δ) 0
  have hg : Tendsto (primeMean g) atTop (𝓝 0) := by
    apply prime_mean_of_convergence
    intro ε hε
    filter_upwards [h] with p hp hprime
    simp [g,max_eq_right (sub_nonpos.mpr (hp hprime)),hε]
  filter_upwards [hg.eventually_lt_const hδ,eventually_ge_atTop 2] with X hx hX
  change primeMean g X<δ at hx
  have hn : 0<X.primeCounting := lt_of_lt_of_le (by decide : 0<Nat.primeCounting 2) (Nat.monotone_primeCounting hX)
  have hpos : (0:ℝ)<X.primeCounting := by exact_mod_cast hn
  have hh := sum_le_sum (s:=Nat.primesLE X) (f:=f) (g:=fun p => g p+δ) (fun p _ =>
    (by linarith only [le_max_left (f p-δ) 0] : f p≤g p+δ))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.primesLE_card_eq_primeCounting] at hh
  unfold primeMean at hx ⊢
  rw [div_le_iff₀ hpos]
  linarith only [hh,(div_lt_iff₀ hpos).mp hx]

theorem represents {d : ℝ} (hd : 0<d) : Represents (fun p => moment p d) (markL1 hd) := by
  intro ε hε
  obtain ⟨K,hK⟩ := ThetaHardyPowerPeriods.uniform hd (by linarith : 0<ε/2)
  obtain ⟨H,hpos,hsize,hhaar⟩ := ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop K).and (ThetaHardyPowerFunction.uniform hd hε))).exists
  refine ⟨H,periodic H d,factorial_period H d,?_,?_⟩
  · apply (mean_control (f:=fun p => |moment p d-periodic H d p|) (by linarith : 0<ε/2) ?_).mono
    · intro X hx
      linarith only [hx]
    · filter_upwards [hK H hsize hpos,eventually_ge_atTop 3] with p hh hp hprime
      exact (hh hprime ((hprime.eq_two_or_odd.resolve_left (by omega)))).le
  · have he := (markIntegrable hd).coeFn_toL1
    have hbound : ∀ᵐ x ∂haar, |markL1 hd x-cylinder H (periodic H d) x| ≤ ε := by
      filter_upwards [he] with x hx
      change markL1 hd x=mark d x at hx
      rw [hx]
      exact (hhaar x).le
    have hi := integral_mono_of_nonneg (μ:=haar) (f:=fun x => |markL1 hd x-cylinder H (periodic H d) x|)
      (ae_of_all _ (fun _ => abs_nonneg _)) (integrable_const ε) hbound
    simpa using hi

theorem weak (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d) :
    Tendsto (empirical (fun p => moment p d)) atTop (𝓝 (haarLaw (markL1 hd))) :=
  empirical_tendsto hAP (represents hd)

theorem haar_mean {d : ℝ} (hd : 0<d) : ∫ x, mark d x ∂haar=center d := by
  have h := integral_mul_left_eq_self (μ:=haar) (mark d) opposite
  simp_rw [reflect hd] at h
  rw [integral_sub (integrable_const _) (markIntegrable hd),integral_const,probReal_univ,one_smul] at h
  linarith only [h]

theorem prime_mean (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d) :
    Tendsto (primeMean (fun p => moment p d)) atTop (𝓝 (center d)) := by
  have h := prime_mean_lipschitz hAP (represents hd) (φ:=id) LipschitzWith.id
  have he : (∫ x, markL1 hd x ∂haar)=∫ x, mark d x ∂haar := integral_congr_ae (markIntegrable hd).coeFn_toL1
  simpa only [id_eq,he,haar_mean hd] using h

#print axioms represents
#print axioms weak
#print axioms prime_mean
end Arxiv.«2501.03234».ThetaHardyPowerPrimeLaw
