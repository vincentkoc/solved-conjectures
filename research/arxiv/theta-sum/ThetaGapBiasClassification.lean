import ThetaCompatibleGapSigns
import ThetaCongruentPrimeSpread

/-! Classification of prime-pair gap moduli that carry any signed second-order bias. -/
namespace Arxiv.«2501.03234».ThetaGapBiasClassification
open Filter Finset Real MeasureTheory ThetaAdditiveGapTable ThetaAdditiveGapKernel ThetaAdditiveGapCounts
open ThetaPrimeLaw ThetaProfiniteUnits ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans ThetaFiniteProjection
open ThetaSameClassEnergy ThetaAlmostPeriodicWindows ThetaAlmostPrimeDistribution ThetaPrimeGapSigns
open scoped Topology
noncomputable section

def Statement (θ : ℝ) : Prop := ∀ (q : ℕ) [NeZero q],
  ((∃ k : ℕ,q=2^k) → ∀ d : ZMod q,0<kernel density d → ∀ H : ℕ → ℕ,
    (∀ᶠ X : ℕ in atTop,Admits θ X (H X)) → Tendsto (fun X => mean d X (H X)) atTop (𝓝 0)) ∧
  ((¬∃ k : ℕ,q=2^k) → ∃ d : ZMod q,∃ A : ℝ,d≠0 ∧ 0<kernel density d ∧ A<0 ∧
    A≤ -(energy q)/(q.totient-1:ℝ) ∧ ∀ H : ℕ → ℕ,(∀ᶠ X : ℕ in atTop,Admits θ X (H X)) →
      Tendsto (fun X => mean (0:ZMod q) X (H X)) atTop (𝓝 (energy q)) ∧
      Tendsto (fun X => mean d X (H X)) atTop (𝓝 A) ∧ Tendsto (fun X => mean (-d) X (H X)) atTop (𝓝 A))

theorem original (h : DistributionInput) (hAP : ProgressionMangoldt) {θ : ℝ} (hθ : 1/6<θ) (ht : θ≤1) :
    Statement θ := by
  let β := (1/6+θ)/2
  have h₀ : 0<θ := by linarith
  have hh := ThetaAlmostPrimeCounts.limit h₀ (show β<θ by dsimp [β];linarith)
    (h β (by dsimp [β];linarith) (by dsimp [β];linarith))
  obtain ⟨F,hF⟩ := exists_haar_representative hAP residual_approximable
  intro q inst
  let u := table hAP F (q:=q)
  let D := kernel (density (q:=q))
  have hφ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hd₀ : 0<D 0 := by change 0<kernel (density (q:=q)) 0;rw [density_zero];positivity
  have he : kernel u 0/D 0=energy q := exact_energy hAP hF
  constructor
  · intro hdy d hd H hH
    have hE : energy q=0 := le_antisymm (le_of_not_gt (fun hp => (ThetaGapSpectralDigits.pos_iff hAP).mp hp hdy))
      (sum_nonneg (fun _ _ => sq_nonneg _))
    have hz := (div_eq_iff hd₀.ne').mp he
    rw [hE,zero_mul,zero] at hz
    have hrow (a : ZMod q) : u a=0 := by
      have ht := (sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (u a))).mp hz a (mem_univ a)
      exact sq_eq_zero_iff.mp ht
    have T := normalized h₀ ht hh hAP hF hH d hd
    change Tendsto _ _ (𝓝 (kernel u d/D d)) at T
    simpa only [kernel,hrow,zero_mul,sum_const_zero,zero_div] using T
  · intro hnd
    have hp := (ThetaGapSpectralDigits.pos_iff hAP).mpr hnd
    obtain ⟨d,hd,hm,B⟩ := ThetaCompatibleGapSigns.weighted_negative hAP hF hp
    let A := kernel u d/D d
    change ((q.totient:ℝ)-1)*A≤ -energy q at B
    have hφ₁ : 1<(q.totient:ℝ) := by
      have hφn := Nat.totient_pos.mpr (NeZero.pos q)
      by_contra! hn
      have hh : (q.totient:ℝ)=1 := le_antisymm hn (by exact_mod_cast hφn)
      rw [hh,sub_self,zero_mul] at B;linarith
    have hA : A≤ -(energy q)/(q.totient-1:ℝ) := (le_div_iff₀ (by linarith)).mpr (mul_comm A _ ▸ B)
    refine ⟨d,A,hd,hm,hA.trans_lt (div_neg_of_neg_of_pos (neg_lt_zero.mpr hp) (by linarith)),hA,?_⟩
    intro H hH
    refine ⟨he ▸ normalized h₀ ht hh hAP hF hH _ hd₀,normalized h₀ ht hh hAP hF hH d hm,?_⟩
    have hD : D (-d)=D d := even _ _
    have T := normalized h₀ ht hh hAP hF hH (-d) (show 0<D (-d) by rw [hD]; exact hm)
    change Tendsto _ _ (𝓝 (kernel u (-d)/D (-d))) at T
    rwa [even u d,hD] at T

#print axioms original
end
end Arxiv.«2501.03234».ThetaGapBiasClassification
