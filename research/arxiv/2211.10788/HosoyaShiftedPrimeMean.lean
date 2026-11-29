import HosoyaShiftedFiniteMean
import HosoyaShiftedDensitySeries

/-! The ordinary prime-sample mean for simultaneous divisors of p+c and
the upper Hosoya value at r+d(p+c). The residue-series approximation is
uniform over offsets r ≤ √x. -/
namespace Arxiv.«2211.10788».ShiftedPrimeTails
open Finset Filter Topology CunninghamChain.PrimeSeedSieve
noncomputable section

theorem uniform_mean_of_bv (bv : BombieriVinogradov) (c d : ℕ) (dp : 0<d) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ x : ℕ in atTop,∀ r≤x.sqrt, |sampleMean x c r d-meanDensity c r d|<ε := by
  have cube : 0<ε/3 := by linarith
  have series := (summable_bound d).hasSum.tendsto_sum_nat
  have sqtop : Tendsto (fun K : ℕ => K^2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop n] with K hi
    exact hi.trans (by nlinarith [Nat.le_mul_self K])
  have diff := (tendsto_const_nhds (x:=(∑' q,densityBound d q))).sub (series.comp sqtop)
  rw [sub_self] at diff
  obtain ⟨K,tail,model⟩ := ((uniform_tail_of_bv bv c d dp cube).and (diff.eventually_lt_const cube)).exists
  filter_upwards [tail,finite_mean_approx bv (K^2) cube] with x large small
  intro r hr
  have approx := small c r d
  have trunc := (model_tail c r d (K^2) dp).trans_lt model
  have upper := large r hr
  rw [split_mean x c r d (K^2)]
  have nn : 0≤(tailCount x c r d (K^2):ℝ)/x.primeCounting := by positivity
  obtain ⟨al,ah⟩ := abs_lt.mp approx
  obtain ⟨bl,bh⟩ := abs_lt.mp trunc
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem fixed_mean_of_bv (bv : BombieriVinogradov) (c r d : ℕ) (dp : 0<d) :
    Tendsto (fun x => sampleMean x c r d) atTop (𝓝 (∑' q,localDensity c r d q)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [uniform_mean_of_bv bv c d dp ep,eventually_ge_atTop (r*r)] with x mean hi
  exact mean r (Nat.le_sqrt.mpr hi)

#print axioms uniform_mean_of_bv
#print axioms fixed_mean_of_bv
end
end Arxiv.«2211.10788».ShiftedPrimeTails
