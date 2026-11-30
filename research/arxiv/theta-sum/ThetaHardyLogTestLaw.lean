import ThetaHardyLogTestRows

/-! Uniform signed quadrature for bounded differentiable tests of the logarithmic row height. -/
noncomputable section
open Real Finset Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyLogTestLaw
open ThetaHardyPrimeExceptionFilter ThetaHardyLogTestRows

def exceptional (K ε : ℝ) (p : ℕ) := ∃ f g : ℝ → ℝ,
  Continuous g ∧ (∀ t,HasDerivAt f (g t) t) ∧ |f (1/2)|≤K ∧
  (∀ t∈Set.Icc (1/2:ℝ) 1,|g t|≤K) ∧ ε≤|test p f-(∫ t in (1/2:ℝ)..1,f t)/2|

theorem original {K ε : ℝ} (hk : 0≤K) (he : 0<ε) : thin (exceptional K ε) := by
  let δ := ε/(2*(K+1))
  have d : 0<δ := div_pos he (by positivity)
  have ok : ∀ᶠ p : ℕ in primes,¬exceptional K ε p := by
    filter_upwards [discrepancy d,odd] with p bd pr
    rintro ⟨f,g,c,D,h₀,h₁,wrong⟩
    have err := ThetaHardyLogTestBound.original (rows p) (coord p) (weight p)
      (fun _ m => inside (by exact_mod_cast pr.1.one_lt) m) bd c D h₁
    have le := mul_le_mul_of_nonneg_left (add_le_add h₀ (le_refl (K/2))) d.le
    have small : δ*(K+K/2)<ε := by
      have e : δ*(2*(K+1))=ε := div_mul_cancel₀ _ (by positivity)
      linarith only [e,mul_pos d (show 0<K/2+2 by linarith)]
    exact (not_le.mpr ((err.trans le).trans_lt small)) wrong
  exact mono (show thin (fun p => ¬¬exceptional K ε p) from ok) (fun _ _ h => not_not_intro h)

end Arxiv.«2501.03234».ThetaHardyLogTestLaw
#print axioms Arxiv.«2501.03234».ThetaHardyLogTestLaw.original
