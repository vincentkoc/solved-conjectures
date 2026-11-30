import ThetaHardyCriticalFloor

/-! Simultaneous critical-window coefficients for the signed upper rows and the square-root-clamped full sum. -/
noncomputable section
open Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyCriticalMomentLaw
open ThetaHardyPrimeExceptionFilter ThetaHardyCriticalMellin ThetaHardyCriticalFloor

def exceptional (L ε : ℝ) (p : ℕ) := ∃ v : ℝ,|v|≤L ∧
  (ε≤|moment p v-curve v| ∨ ε≤|momentFloor p v-(curve v+exp (v/2)/4)|)

theorem original {L ε : ℝ} (hL : 0≤L) (he : 0<ε) : thin (exceptional L ε) := by
  let C := exp L
  have c : 0<C := exp_pos _
  let δ := ε/(2*(1+2*C))
  have d : 0<δ := div_pos he (by positivity)
  have E : ∀ᶠ p : ℕ in primes,¬ThetaHardyCriticalMellin.exceptional L δ p :=
    show thin _ from mono (ThetaHardyCriticalMellin.original hL d) (fun _ _ h => Classical.not_not.mp h)
  have T := Metric.tendsto_nhds.mp ThetaHardyBandLocalization.total δ d
  have ok : ∀ᶠ p : ℕ in primes,¬exceptional L ε p := by
    filter_upwards [E,T,odd] with p g tot pr
    rintro ⟨v,m,w⟩
    have V := lt_of_not_ge (fun h => g ⟨v,m,h⟩)
    have Z := lt_of_not_ge (fun h => g ⟨0,by simpa using hL,h⟩)
    rw [formula] at Z
    norm_num only [if_true] at Z
    rw [Real.dist_eq] at tot
    have e : δ*(2*(1+2*C))=ε := div_mul_cancel₀ _ (by positivity)
    have G : δ*(1+2*C)<ε := by nlinarith only [e,mul_pos d (show 0<1+2*C by positivity)]
    have low : δ<ε := by nlinarith only [G,mul_pos d c]
    rcases w with h|h
    · exact (not_le.mpr (V.trans low)) h
    rw [decompose pr.1 pr.2] at h
    have A : |((S p:ℝ)/((p:ℝ)*log p)-moment p 0)-1/4|≤2*δ := by
      rw [abs_lt] at Z tot
      rw [abs_le]
      constructor <;> linarith
    have ex : exp (v/2)≤C := exp_le_exp.mpr (by linarith only [(abs_le.mp m).2,hL])
    have B := mul_le_mul ex A (abs_nonneg _) c.le
    have triangle := abs_add_le (moment p v-curve v) (exp (v/2)*(((S p:ℝ)/((p:ℝ)*log p)-moment p 0)-1/4))
    rw [abs_mul,abs_of_pos (exp_pos _)] at triangle
    have smaller := triangle.trans (add_le_add V.le B)
    have I : moment p v+exp (v/2)*((S p:ℝ)/((p:ℝ)*log p)-moment p 0)-(curve v+exp (v/2)/4)=
        (moment p v-curve v)+exp (v/2)*(((S p:ℝ)/((p:ℝ)*log p)-moment p 0)-1/4) := by ring
    rw [I] at h
    nlinarith only [h,smaller,G]
  exact mono (show thin (fun p => ¬¬exceptional L ε p) from ok) (fun _ _ h => not_not_intro h)

theorem progression {L ε : ℝ} (hL : 0≤L) (he : 0<ε) :
    Summable (ThetaPrimeProgressions.primeRecip (exceptional L ε)) ∧
    ∀ (q : ℕ) [NeZero q] (r : ZMod q),IsUnit r → ¬Summable
      (ThetaPrimeProgressions.primeRecip (fun p => (p:ZMod q)=r ∧ ¬exceptional L ε p)) := by
  have sum := ThetaPrimeProgressions.summable_primeRecip_of_count _ (original hL he)
  exact ⟨sum,fun _ _ _ hr => ThetaHardyCentralBand.progression sum hr⟩

end Arxiv.«2501.03234».ThetaHardyCriticalMomentLaw
#print axioms Arxiv.«2501.03234».ThetaHardyCriticalMomentLaw.original
#print axioms Arxiv.«2501.03234».ThetaHardyCriticalMomentLaw.progression
