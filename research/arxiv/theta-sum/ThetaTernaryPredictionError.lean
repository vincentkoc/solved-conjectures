import ThetaPrimeSummandSpectrum

/-! Irreducible error of the ternary predictor, including arbitrary uniformly
squarefree-periodic corrections. -/
namespace Arxiv.«2501.03234».ThetaTernaryPredictionError
open Finset Filter Real ThetaTernaryConductorLoss ThetaNaturalPrimeMeans ThetaPeriodMeans
open ThetaCharacterPrimeMeans ThetaPrimeTargetSummands ThetaTernaryResidualProfile
open ThetaPrimitiveSpectrum ThetaCharacterCoefficient ThetaCharacterThree UniqueFactorizationMonoid
open scoped Topology
noncomputable section

theorem periodic {M : ℕ} (hM : 0<M) (hs : Squarefree M) {g : ℕ → ℝ} (hg : OnMod M g) :
    SquarefreePrediction g := by
  intro ε hε
  exact ⟨M,hM,hs,g,hg,Eventually.of_forall (fun n _ => by simpa using hε.le)⟩

theorem add {f g : ℕ → ℝ} (hf : SquarefreePrediction f) (hg : SquarefreePrediction g) :
    SquarefreePrediction (fun n => f n+g n) := by
  intro ε hε
  obtain ⟨m,hm,hms,u,hu,hfu⟩ := hf _ (half_pos hε)
  obtain ⟨n,hn,hns,v,hv,hgv⟩ := hg _ (half_pos hε)
  have hmn := (Nat.mul_pos hm hn).ne'
  have hu' := onMod_lift ((dvd_radical_iff hms.isRadical hmn).mpr (dvd_mul_right m n)) hu
  have hv' := onMod_lift ((dvd_radical_iff hns.isRadical hmn).mpr (dvd_mul_left n m)) hv
  refine ⟨radical (m*n),Nat.radical_pos _,squarefree_radical,fun j => u j+v j,
    fun j => congrArg₂ (·+·) (hu' j) (hv' j),?_⟩
  filter_upwards [hfu,hgv] with j h₁ h₂ hj
  rw [show f j+g j-(u j+v j)=(f j-u j)+(g j-v j) by ring]
  exact (abs_add_le ..).trans (by linarith only [h₁ hj,h₂ hj])

theorem obstruction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (ho : Odd q) (hq : 1<q) (hsq : ¬Squarefree q) {f : ℕ → ℝ} (hf : SquarefreePrediction f)
    (hAP : ProgressionMangoldt) {c : ℝ} (hc : c<‖coefficient χ‖) :
    ∀ᶠ X : ℕ in atTop,c<primeMean (fun p => |residual p-f p|) X := by
  have h := (prime_correlation χ hχ ho hq hAP).sub
    (zero χ (by rwa [show χ.conductor=q from hχ]) hf hAP)
  rw [sub_zero] at h
  filter_upwards [h.norm.eventually_const_lt hc] with X hx
  exact hx.trans_le (ThetaTernaryConductorLoss.compare χ residual f X)

theorem corrected {θ : ℝ} (h : Models θ) (hAP : ProgressionMangoldt)
    {g : ℕ → ℝ} (hg : SquarefreePrediction g) :
    ∀ᶠ X : ℕ in atTop,
      1/32<primeMean (fun p => |(S p:ℝ)/p-log p/2-(summand θ p residual+g p)|) X := by
  apply obstruction ThetaSexticNine.chi ThetaSexticNine.chi_primitive (by decide) (by decide) _
    (add (predictor h) hg) hAP nine_bound
  exact fun hs => (by decide : ¬IsUnit (3:ℕ)) (hs 3 (dvd_refl _))

theorem uncorrected {θ : ℝ} (h : Models θ) (hAP : ProgressionMangoldt)
    {c : ℝ} (hc : c<2*characterConstant/3) :
    ∀ᶠ X : ℕ in atTop,c<primeMean (fun p => |(S p:ℝ)/p-log p/2-summand θ p residual|) X := by
  have ht := (prime_character_exact hAP).sub (means h hAP).2
  rw [show characterConstant-characterConstant/3=2*characterConstant/3 by ring] at ht
  filter_upwards [ht.eventually_const_lt hc] with X hx
  apply hx.trans_le
  change primeMean _ X-primeMean _ X≤primeMean (fun p => |residual p-summand θ p residual|) X
  rw [primeMean,primeMean,primeMean,←sub_div,←sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (α:=ℝ) X.primeCounting)
  apply sum_le_sum
  intro p _
  rw [←mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  unfold ThetaCharacterThree.chi
  split_ifs <;> norm_num

#print axioms periodic
#print axioms add
#print axioms obstruction
#print axioms corrected
#print axioms uncorrected
end
end Arxiv.«2501.03234».ThetaTernaryPredictionError
