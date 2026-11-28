import ThetaTernaryCharacterTransform
import ThetaTernarySquarefreeSpectrum
import ThetaLevelCoefficients

/-! Squarefree multipliers of periodic approximants averaged over prime targets. -/
namespace Arxiv.«2501.03234».ThetaTernaryPeriodicSpectrum
open Finset Filter Complex ThetaTernaryResidueKernel ThetaTernaryPeriodicBias ThetaTernaryPrimeFactors
open ThetaTernaryCharacterTransform ThetaNaturalPrimeMeans ThetaPeriodMeans ThetaDirichletRows
open ThetaPrimitiveSpectrum ThetaConditionalRows ThetaLevelCoefficients DirichletCharacter
open scoped Topology
noncomputable section

def factor (q : ℕ) : ℂ := ∏ p∈q.primeFactors,1/((p:ℂ)^2-3*p+3)
private theorem pos_den {p : ℕ} (hp : p.Prime) : 1≤(p:ℝ)^2-3*p+3 := by
  have h : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤(p:ℝ)-1 by linarith)]

private theorem real_factor (q : ℕ) : factor q=
    ((∏ p∈q.primeFactors,1/((p:ℝ)^2-3*p+3):ℝ):ℂ) := by
  simp [factor]

theorem factor_ne (q : ℕ) : factor q≠0 := by
  rw [real_factor,Complex.ofReal_ne_zero]
  apply (prod_pos _).ne'
  intro p hp
  exact one_div_pos.mpr (zero_lt_one.trans_le (pos_den (Nat.mem_primeFactors.mp hp).1))

theorem norm_factor (q : ℕ) : ‖factor q‖≤1 := by
  rw [real_factor,Complex.norm_real,Real.norm_eq_abs,abs_prod]
  apply prod_le_one
  · intro _ _;exact abs_nonneg _
  · intro p hp
    have hd := pos_den (Nat.mem_primeFactors.mp hp).1
    rw [abs_of_pos (one_div_pos.mpr (zero_lt_one.trans_le hd)),div_le_iff₀ (zero_lt_one.trans_le hd),one_mul]
    exact hd

def unitAvg (M : ℕ) [NeZero M] (f : ℕ → ℂ) := (∑ u : (ZMod M)ˣ,f (u:ZMod M).val)/(M.totient:ℂ)

theorem periodic {M : ℕ} [NeZero M] (hAP : ProgressionMangoldt) {f : ℕ → ℂ} (hf : OnMod M f) :
    Tendsto (primeMeanC f) atTop (𝓝 (unitAvg M f)) := by
  apply complex_limit
  · simp only [meanC_re,unitAvg,div_natCast_re,re_sum]
    exact periodic_prime_mean hAP (fun p => congrArg re (hf p))
  · simp only [meanC_im,unitAvg,div_natCast_im,im_sum]
    exact periodic_prime_mean hAP (fun p => congrArg im (hf p))

theorem finite {M q : ℕ} [NeZero M] [NeZero q] (hd : q∣M) (hs : Squarefree q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (g : ℕ → ℝ) :
    unitAvg M (fun n => symbol χ n*(image M g n:ℂ))=
      factor q*unitAvg M (fun n => symbol χ n*(g n:ℂ)) := by
  have hh := fourier hd χ (fun x : (ZMod M)ˣ => g (x:ZMod M).val)
  have hc (x : (ZMod M)ˣ) : ZMod.castHom hd (ZMod q) (x:ZMod M)=((x:ZMod M).val:ZMod q) := by
    rw [←ZMod.natCast_zmod_val (x:ZMod M),map_natCast,ZMod.natCast_zmod_val]
  simp_rw [hc] at hh
  rw [project hd hs,ThetaTernarySquarefreeSpectrum.value q hs _ ((conductor_inv χ).trans hχ)] at hh
  unfold unitAvg
  simp only [ThetaTernaryPeriodicBias.image,ZMod.natCast_zmod_val,symbol,←mul_div_assoc,factor]
  rw [hh]

theorem pair {M q : ℕ} [NeZero M] [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hs : Squarefree q) (hAP : ProgressionMangoldt)
    (g : ℕ → ℝ) (hg : OnMod M g) :
    ∃ A : ℂ, Tendsto (primeMeanC (fun p => symbol χ p*(g p:ℂ))) atTop (𝓝 A) ∧
      Tendsto (primeMeanC (fun p => symbol χ p*(image M g p:ℂ))) atTop (𝓝 (factor q*A)) := by
  by_cases hd : q∣M
  · let w := symbol χ
    have hw : OnMod M w := onMod_lift hd (fun p => by simp only [w,symbol,ZMod.natCast_mod])
    have h (f : ℕ → ℝ) (hf : OnMod M f) : OnMod M (fun n => w n*(f n:ℂ)) :=
      fun p => congrArg₂ (·*·) (hw p) (congrArg ofReal (hf p))
    refine ⟨_,periodic hAP (h g hg),?_⟩
    rw [←finite hd hs χ hχ g]
    exact periodic hAP (h _ (ThetaTernaryPeriodicBias.period g))
  · have hm : ¬χ.conductor∣M := by rwa [show χ.conductor=q from hχ]
    refine ⟨0,blind_limit χ hm hAP hg,?_⟩
    simpa only [mul_zero] using blind_limit χ hm hAP (ThetaTernaryPeriodicBias.period (M:=M) g)

#print axioms finite
#print axioms pair
end
end Arxiv.«2501.03234».ThetaTernaryPeriodicSpectrum
