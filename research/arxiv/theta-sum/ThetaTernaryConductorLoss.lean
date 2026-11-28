import ThetaTernarySquarefreeRows
import ThetaPrimeTargetSummands
import ThetaPrimitiveSpectrum

/-! Prime-target ternary averaging loses every nonsquarefree character component,
including the visible conductor-nine component of the original residual. -/
namespace Arxiv.«2501.03234».ThetaTernaryConductorLoss
open Finset Filter Real ThetaPrimitiveSpectrum ThetaDirichletRows ThetaNaturalPrimeMeans ThetaPeriodMeans
open ThetaTernaryResidualProfile ThetaCharacterPrimeMeans ThetaPrimeTargetSummands
open ThetaTernaryPeriodicBias UniqueFactorizationMonoid
open scoped Topology
noncomputable section
local instance (k : ℕ) : NeZero k.factorial := ⟨(Nat.factorial_pos k).ne'⟩

def SquarefreePrediction (f : ℕ → ℝ) := ∀ ε : ℝ,0<ε → ∃ M : ℕ,0<M ∧ Squarefree M ∧
  ∃ g : ℕ → ℝ,OnMod M g ∧ ∀ᶠ n : ℕ in atTop, Odd n → |f n-g n|≤ε

theorem predictor {θ : ℝ} (h : Models θ) :
    SquarefreePrediction (fun n => summand θ n ThetaCharacterPrimeMeans.residual) := by
  intro ε hε
  obtain ⟨k,g,_,_,_,ha⟩ := h (ε/2) (half_pos hε)
  refine ⟨radical k.factorial,Nat.radical_pos _,squarefree_radical, image k.factorial g,
    ThetaTernarySquarefreeRows.period _,?_⟩
  simpa only [show 2*(ε/2)=ε by ring] using ha

theorem compare {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (f g : ℕ → ℝ) (X : ℕ) :
    ‖primeMeanC (fun p => symbol χ p*(f p:ℂ)) X-primeMeanC (fun p => symbol χ p*(g p:ℂ)) X‖≤
      primeMean (fun p => |f p-g p|) X := by
  rw [primeMeanC,primeMeanC,←sub_div,←sum_sub_distrib,norm_div,Complex.norm_natCast,primeMean]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (α:=ℝ) X.primeCounting)
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro p _
  rw [←mul_sub,←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)

theorem zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : ¬Squarefree χ.conductor)
    {f : ℕ → ℝ} (hf : SquarefreePrediction f) (hAP : ProgressionMangoldt) :
    Tendsto (primeMeanC (fun p => symbol χ p*(f p:ℂ))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/4
  have hη : 0<η := by dsimp [η];positivity
  obtain ⟨M,hM,hs,g,hg,h⟩ := hf η hη
  let : NeZero M := ⟨hM.ne'⟩
  have hb := blind_limit χ (fun (hd : χ.conductor∣M) => hq (hs.squarefree_of_dvd hd)) hAP hg
  have he := ThetaPrimeMarkTransfer.eventual (f:=fun p => |f p-g p|) (g:=fun _ => (0:ℝ))
    hη (by
      filter_upwards [h,eventually_gt_atTop (2:ℕ)] with n hn hn' hp
      simpa only [sub_zero,abs_abs] using hn (hp.odd_of_ne_two (by omega)))
  filter_upwards [he,Metric.tendsto_nhds.mp hb η hη] with X he hb
  simp only [primeMean,sum_const_zero,zero_div,sub_zero] at he
  have h₁ := compare χ f g X
  have ht := dist_triangle (primeMeanC (fun p => symbol χ p*(f p:ℂ)) X)
    (primeMeanC (fun p => symbol χ p*(g p:ℂ)) X) 0
  simp only [dist_eq_norm,sub_zero] at ht hb ⊢
  change |primeMean (fun p => |f p-g p|) X|≤2*η at he
  have hh := (le_abs_self _).trans he
  dsimp [η] at hh hb
  linarith only [ht,h₁,hh,hb,hε]

theorem loss {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (ho : Odd q) (hq : 1<q) (hsq : ¬Squarefree q) {θ : ℝ} (ht : Models θ)
    (hAP : ProgressionMangoldt) {c : ℝ} (hc : c<‖coefficient χ‖) :
    ∀ᶠ X : ℕ in atTop,c<primeMean (fun p => |residual p-summand θ p residual|) X := by
  let f := fun p => summand θ p residual
  have h := (prime_correlation χ hχ ho hq hAP).sub (zero χ (by rwa [show χ.conductor=q from hχ])
    (predictor ht) hAP)
  rw [sub_zero] at h
  filter_upwards [h.norm.eventually_const_lt hc] with X hx
  exact hx.trans_le (compare χ residual f X)

theorem nine {θ : ℝ} (h : Models θ) (hAP : ProgressionMangoldt) :
    ∀ᶠ X : ℕ in atTop, 1/32<primeMean (fun p => |residual p-summand θ p residual|) X := by
  apply loss ThetaSexticNine.chi ThetaSexticNine.chi_primitive (by decide) (by decide) _ h hAP nine_bound
  exact fun hs => (by decide : ¬IsUnit (3:ℕ)) (hs 3 (dvd_refl _))

#print axioms predictor
#print axioms zero
#print axioms loss
#print axioms nine
end
end Arxiv.«2501.03234».ThetaTernaryConductorLoss
