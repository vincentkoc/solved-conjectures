import HosoyaPrimeGcdTightness
import HosoyaShiftedGcdResidueModels

/-! Completion of the finite reduced-residue histograms in ℓ¹. -/
namespace Arxiv.«2211.10788».ShiftedGcdLaw
open Filter Topology CunninghamChain.PrimeSeedSieve
noncomputable section

theorem models_cauchy (bv : BombieriVinogradov) (c d : ℕ) (dp : 0<d) {ε : ℝ} (ep : 0<ε) :
    ∃ J : ℕ, ∀ j≥J, ∀ k≥J, ∀ r, dist (model j c r d) (model k c r d)<ε := by
  have pos : 0<ε/4 := by positivity
  obtain ⟨J,clip⟩ := empirical_clipping bv c d dp pos
  refine ⟨J,?_⟩
  intro j hj k hk r
  have all := ((clip.and (clipped_approximation bv j pos)).and
    (clipped_approximation bv k pos)).and (eventually_ge_atTop (r*r))
  obtain ⟨x,⟨⟨ok,aj⟩,ak⟩,big⟩ := all.exists
  have near (l : ℕ) (lh : J≤l)
      (a : ‖empirical x (clipped l.factorial c r d)-model l c r d‖<ε/4) :
      dist (model l c r d) (empirical x (value c r d))<ε/2 := by
    have t := dist_triangle (model l c r d) (empirical x (clipped l.factorial c r d))
      (empirical x (value c r d))
    rw [dist_comm (model l c r d) (empirical x (clipped l.factorial c r d)),
      dist_eq_norm (empirical x (clipped l.factorial c r d)) _,
      dist_eq_norm (empirical x (clipped l.factorial c r d)) _] at t
    linarith [ok l lh r (Nat.le_sqrt.mpr big)]
  have endp := dist_triangle_right (model j c r d) (model k c r d) (empirical x (value c r d))
  linarith [near j hj (aj c r d),near k hk (ak c r d)]

def law (c r d : ℕ) : Histogram := limUnder atTop (fun j => model j c r d)

theorem model_tendsto (bv : BombieriVinogradov) (c r d : ℕ) (dp : 0<d) :
    Tendsto (fun j => model j c r d) atTop (𝓝 (law c r d)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  obtain ⟨J,h⟩ := models_cauchy bv c d dp ep
  exact ⟨J,fun j hj k hk => h j hj k hk r⟩

theorem uniform_model_limit (bv : BombieriVinogradov) (c d : ℕ) (dp : 0<d) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ j : ℕ in atTop, ∀ r, dist (model j c r d) (law c r d)<ε := by
  obtain ⟨J,h⟩ := models_cauchy bv c d dp (half_pos ep)
  filter_upwards [eventually_ge_atTop J] with j hj
  intro r
  have l := (tendsto_const_nhds (x:=model j c r d)).dist (model_tendsto bv c r d dp)
  exact (le_of_tendsto l ((eventually_ge_atTop J).mono fun k hk => (h j hj k hk r).le)).trans_lt (half_lt_self ep)

#print axioms models_cauchy
#print axioms uniform_model_limit
end
end Arxiv.«2211.10788».ShiftedGcdLaw
