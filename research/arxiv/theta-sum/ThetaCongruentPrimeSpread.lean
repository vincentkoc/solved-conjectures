import ThetaSameClassMarginals
import ThetaGapVarianceExhaustion
import ThetaSharpPeriodBudget

/-! Exact mean-square separation of the residuals of two nearby primes
conditioned to agree modulo q. -/
namespace Arxiv.«2501.03234».ThetaCongruentPrimeSpread
open Filter Finset Real MeasureTheory ThetaPrimeLaw ThetaProfiniteUnits ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaPairBiasThree ThetaLevelCoefficients ThetaFiniteProjection
open ThetaSameClassMarginals ThetaAlmostPeriodicWindows ThetaGapBiasThree ThetaAdditiveGapLimit
open ThetaDiagonalConstant ThetaAlmostPrimeDistribution
open scoped Topology
noncomputable section

def spread (q : ℕ) [NeZero q] (X H : ℕ) :=
  total (gap (0:ZMod q) X H) (fun z => (z.1-z.2)^2)/(gap (0:ZMod q) X H).card

theorem pair_limits {θ : ℝ} (hθ : 0<θ) (ht : θ≤1) (h : Equidistributed θ) (hAP : ProgressionMangoldt)
    {F : G →₁[haar] ℝ} (hF : Represents residual F) {V : ℝ}
    (hV : Tendsto (primeMean (fun p => (centered p)^2)) atTop (𝓝 V))
    {H : ℕ → ℕ} (hH : ∀ᶠ X : ℕ in atTop,Admits θ X (H X)) (q : ℕ) [NeZero q] :
    Tendsto (fun X => ThetaPrimeGapSigns.mean (0:ZMod q) X (H X)) atTop (𝓝 (energy q)) ∧
    Tendsto (fun X => spread q X (H X)) atTop (𝓝 (2*(V-energy q))) := by
  have hφ : 0<1/(q.totient:ℝ) := by have := Nat.totient_pos.mpr (NeZero.pos q);positivity
  have T := ThetaPrimeGapSigns.normalized hθ ht h hAP hF hH (0:ZMod q)
    ((ThetaSameClassEnergy.density_zero (q:=q)).symm ▸ hφ)
  rw [ThetaSameClassEnergy.exact_energy hAP hF] at T
  refine ⟨T,?_⟩
  let f (x : ℝ) := (center x)^2
  have hg := ThetaResidualMoments.centered_growth diagonalConstant 2
  have M (s : Bool) := marginal (q:=q) hθ ht h hAP hF hH (f:=f) (by unfold f ThetaPairBiasThree.center;fun_prop)
    (by positivity) 2 hg hV s
  have L := ((M true).add (M false)).sub (T.const_mul 2)
  rw [show V+V-2*energy q=2*(V-energy q) by ring] at L
  apply L.congr
  intro X
  simp only [spread,ThetaPrimeGapSigns.mean,←mul_div_assoc,←add_div,←sub_div,total,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro z _
  simp only [f,Function.comp_apply,side,if_true,Bool.false_eq_true,if_false,test,ThetaPairBiasThree.center]
  ring

theorem spread_criterion {m : ℕ → ℕ} [∀ j,NeZero (m j)] {V : ℝ}
    (hV : Tendsto (primeMean (fun p => (centered p)^2)) atTop (𝓝 V)) (hAP : ProgressionMangoldt) :
    Tendsto (fun j => 2*(V-energy (m j))) atTop (𝓝 0) ↔ ∀ q : ℕ,Odd q → ∀ᶠ j in atTop,q∣m j := by
  rw [←ThetaGapVarianceExhaustion.criterion hV hAP]
  constructor
  · intro h
    simpa only [zero_div,sub_zero,Function.comp_def] using
      (show Tendsto (fun j => V-(2*(V-energy (m j)))/2) atTop (𝓝 (V-0/2)) from
        tendsto_const_nhds.sub (h.div_const 2)).congr (fun j => by ring : ∀ j,V-2*(V-energy (m j))/2=energy (m j))
  · intro h
    simpa only [sub_self,mul_zero] using ((tendsto_const_nhds (x:=V)).sub h).const_mul (2:ℝ)

def Statement (θ : ℝ) : Prop := ∃ V : ℝ,
  Tendsto (primeMean (fun p => (((S p:ℝ)/p-log p/2)-diagonalConstant)^2)) atTop (𝓝 V) ∧
  (∀ (q : ℕ) [NeZero q],∀ H : ℕ → ℕ,(∀ᶠ X : ℕ in atTop,Admits θ X (H X)) →
    Tendsto (fun X => ThetaPrimeGapSigns.mean (0:ZMod q) X (H X)) atTop (𝓝 (energy q)) ∧
    Tendsto (fun X => spread q X (H X)) atTop (𝓝 (2*(V-energy q)))) ∧
  (∀ (q : ℕ) [NeZero q],0<energy q ↔ ¬∃ k : ℕ,q=2^k) ∧
  (∀ (m : ℕ → ℕ) [∀ j,NeZero (m j)],Tendsto (fun j => 2*(V-energy (m j))) atTop (𝓝 0) ↔
    ∀ q : ℕ,Odd q → ∀ᶠ j in atTop,q∣m j) ∧
  ∃ C : ℝ,0<C ∧ ∀ᶠ Y : ℕ in atTop,
    (∀ (q : ℕ) [NeZero q],log q≤6*Y → 2/((1048576*128^2)*(Y:ℝ)*log Y)≤2*(V-energy q)) ∧
    (log (Nat.lcmUpto Y)≤6*Y ∧ 2*(V-energy (Nat.lcmUpto Y))≤C/((Y:ℝ)*log Y))

theorem original (h : DistributionInput) (hAP : ProgressionMangoldt) {θ : ℝ} (hθ : 1/6<θ) (ht : θ≤1) :
    Statement θ := by
  let β := (1/6+θ)/2
  have h₀ : 0<θ := by linarith
  have hh := ThetaAlmostPrimeCounts.limit h₀ (show β<θ by dsimp [β];linarith)
    (h β (by dsimp [β];linarith) (by dsimp [β];linarith))
  obtain ⟨F,hF⟩ := exists_haar_representative hAP residual_approximable
  obtain ⟨_,V,_,_,_,_,hV,_⟩ := S_prime_class_statistics hAP
  refine ⟨V,hV,fun q _ H hH => pair_limits h₀ ht hh hAP hF hV hH q,fun _ _ => ThetaGapSpectralDigits.pos_iff hAP,
    fun _ _ => spread_criterion hV hAP,?_⟩
  obtain ⟨C,hC,B⟩ := ThetaPeriodBudget.period_budget hV hAP
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [B] with Y hy
  exact ⟨fun q _ hq => by simpa only [mul_one,←mul_div_assoc] using mul_le_mul_of_nonneg_left (hy.1 q hq) (by norm_num : (0:ℝ)≤2),
    hy.2.1,by rw [mul_div_assoc];exact mul_le_mul_of_nonneg_left hy.2.2 (by norm_num)⟩

#print axioms original
#print axioms pair_limits
#print axioms spread_criterion
end
end Arxiv.«2501.03234».ThetaCongruentPrimeSpread
