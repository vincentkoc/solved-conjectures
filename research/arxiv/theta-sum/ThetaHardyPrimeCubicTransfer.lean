import ThetaLiftedPrimeMeasures
import ThetaPrimeLaw

/-! Cubic moment transfer from weak convergence of prime laws and a fourth-moment bound. -/
noncomputable section
open Finset Filter Topology MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaHardyPrimeCubicTransfer
open ThetaNaturalPrimeMeans ThetaPrimeLaw

def cap (N : ℕ) (v : ℝ) := min (|v|^3) ((N:ℝ)^3)
lemma continuous_cap (N : ℕ) : Continuous (cap N) := by unfold cap;fun_prop
lemma nn (N : ℕ) (v : ℝ) : 0≤cap N v := le_min (by positivity) (by positivity)

lemma bounded (N : ℕ) {f : ℕ → ℝ} {ν : ProbabilityMeasure ℝ}
    (h : Tendsto (ThetaLiftedPrimeMeasures.empirical f) atTop (𝓝 ν)) :
    Tendsto (primeMean (fun p => cap N (f p))) atTop (𝓝 (∫ x,cap N x ∂ν)) := by
  let ψ := BoundedContinuousFunction.mkOfBound (⟨cap N,continuous_cap N⟩ : C(ℝ,ℝ)) (2*(N:ℝ)^3) (fun a b => by
    rw [Real.dist_eq]
    change |cap N a-cap N b|≤_
    exact (abs_sub ..).trans (by
      rw [abs_of_nonneg (nn ..),abs_of_nonneg (nn ..)]
      dsimp [cap];linarith only [min_le_right (|a|^3) ((N:ℝ)^3),min_le_right (|b|^3) ((N:ℝ)^3)]))
  have L := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h ψ
  apply L.congr'
  filter_upwards [eventually_ge_atTop 2] with X hx
  exact ThetaLiftedPrimeMeasures.integral hx f (continuous_cap N).measurable

lemma approximation {Y : ThetaProfiniteUnits.G → ℝ} (hm : Measurable Y)
    (hi : Integrable (fun x => |Y x|^3) ThetaProfiniteUnits.haar) :
    Tendsto (fun N => ∫ x,cap N (Y x) ∂ThetaProfiniteUnits.haar) atTop
      (𝓝 (∫ x,|Y x|^3 ∂ThetaProfiniteUnits.haar)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => |Y x|^3)
  · intro k;exact ((continuous_cap k).measurable.comp hm).aestronglyMeasurable
  · exact hi
  · intro k;exact Eventually.of_forall (fun x => by rw [Real.norm_of_nonneg (nn ..)];exact min_le_left ..)
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop |Y x|] with N H
    exact (min_eq_left (pow_le_pow_left₀ (abs_nonneg _) H 3)).symm

lemma error {N : ℕ} (hn : 0<N) (x : ℝ) : |x|^3≤cap N x+x^4/N := by
  have np : (0:ℝ)<N := Nat.cast_pos.mpr hn
  have e := Even.pow_abs (by decide : Even 4) x
  by_cases h : |x|≤N
  · rw [cap,min_eq_left (pow_le_pow_left₀ (abs_nonneg _) h 3)]
    exact le_add_of_nonneg_right (div_nonneg (by positivity) np.le)
  · have lo : |x|^3≤x^4/N := (le_div_iff₀ np).mpr (by
      have v := mul_le_mul_of_nonneg_left (le_of_not_ge h) (pow_nonneg (abs_nonneg x) 3)
      nlinarith only [e,v])
    exact lo.trans (le_add_of_nonneg_left (nn ..))

theorem moment {f : ℕ → ℝ} {ν : ProbabilityMeasure ℝ} {Y : ThetaProfiniteUnits.G → ℝ}
    (hm : Measurable Y) (hi : Integrable (fun x => |Y x|^3) ThetaProfiniteUnits.haar)
    (eq : (ν : Measure ℝ)=ThetaProfiniteUnits.haar.map Y)
    (W : Tendsto (ThetaLiftedPrimeMeasures.empirical f) atTop (𝓝 ν))
    {B : ℝ} (four : ∀ᶠ X : ℕ in atTop,primeMean (fun p => f p^4) X≤B) :
    Tendsto (primeMean (fun p => |f p|^3)) atTop (𝓝 (∫ x,|Y x|^3 ∂ThetaProfiniteUnits.haar)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/4
  have pos : 0<δ := div_pos he (by norm_num)
  have Z : Tendsto (fun k : ℕ => B/(k:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨k,hk,hz,ha⟩ := ((eventually_ge_atTop 1).and
    ((Z.eventually_lt_const pos).and (Metric.tendsto_nhds.mp (approximation hm hi) _ pos))).exists
  have L := bounded k W
  rw [eq,integral_map hm.aemeasurable (continuous_cap k).aestronglyMeasurable] at L
  filter_upwards [four,Metric.tendsto_nhds.mp L _ pos] with X hx hh
  have lo := mean_mono (fun p => min_le_left (|f p|^3) ((k:ℝ)^3)) X
  have high := mean_mono (fun p => error hk (f p)) X
  rw [mean_add] at high
  have div : primeMean (fun p => f p^4/k) X=primeMean (fun p => f p^4) X/k := by
    unfold primeMean;rw [←sum_div];ring
  rw [div] at high
  have v := div_le_div_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) k)
  change primeMean (fun p => cap k (f p)) X≤_ at lo
  rw [Real.dist_eq,abs_lt] at hh ha ⊢
  dsimp only [δ] at hh ha hz
  constructor <;> linarith only [hh.1,hh.2,ha.1,ha.2,lo,high,hz,v,he]

#print axioms moment
end Arxiv.«2501.03234».ThetaHardyPrimeCubicTransfer
