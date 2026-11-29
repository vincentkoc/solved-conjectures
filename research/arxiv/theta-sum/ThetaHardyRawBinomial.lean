import ThetaHardyProductIncrements
import ThetaHardyBinomialSamples

/-! The binomial model is the pointwise limit of finite sums over its product layers, at every unit. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyRawBinomial
open ThetaHardyProductIncrements ThetaHardyEndpointWeights ThetaHardyEndpointTriangles ThetaHardyBinomialWeights
open ThetaHardyPowerFunction ThetaHardyPowerReflection ThetaProfiniteUnits ThetaHardyBinomialSamples

def finite (k : ℕ) (d : ℝ) (N : ℕ) (x : G) :=
  ∑ z∈triangle N,weight k d (z.1*z.2)*summand 0 z x

lemma multiply {N : ℕ} {z : ℕ×ℕ} (hz : z∈triangle N) (d : ℝ) (x : G) :
    multiplier d (z.1*z.2)*summand 0 z x=summand d z x := by
  obtain ⟨hp,hb,_⟩ := ThetaHardyEndpointTriangles.mem.mp hz
  have pos : 0<ThetaSignedExtremeSpectrum.weight z := by unfold ThetaSignedExtremeSpectrum.weight;positivity
  have eq : multiplier d (z.1*z.2)*ThetaSignedExtremeSpectrum.weight z=ThetaSignedExtremeSpectrum.weight z^(1+d) := by
    rw [add_comm 1 d,rpow_add_one pos.ne'];rfl
  by_cases h : primitive z
  · simp only [summand,ThetaHardyPowerFunction.term,aTerm,if_pos h,show ¬(primitive z ∧ z.2=1) by omega,
      if_false,sub_zero,add_zero,rpow_one]
    rw [mul_left_comm,eq]
  · simp [summand,ThetaHardyPowerFunction.term,aTerm,h]

lemma expansion (k : ℕ) (d : ℝ) (N : ℕ) (x : G) :
    finite k d N x=∑ j∈range k,coefficient k j*∑ z∈window N,summand (degree d j) z x := by
  simp_rw [←triangle_eq,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [←ThetaHardyBinomialWeights.expansion,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc,multiply hz]

theorem limit (k : ℕ) {d : ℝ} (hd : 0<d) (x : G) :
    Tendsto (fun N => finite k d N x) atTop (𝓝 (model k d x)) := by
  have H (j : ℕ) : Tendsto (fun N => ∑ z∈window N,summand (degree d j) z x) atTop (𝓝 (centered (degree d j) x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [ThetaHardyEndpointWeights.uniform (degree_pos hd j) he] with N h
    exact h x
  exact (tendsto_finsetSum (range k) (fun j _ => (H j).const_mul (coefficient k j))).congr
    (fun N => (expansion k d N x).symm)

lemma next (k N : ℕ) (d : ℝ) (x : G) : finite k d (N+1) x-finite k d N x=
    weight k d (N+1)*(raw (N+1) x-raw N x) := by
  rw [finite,finite,raw,raw,←sum_sdiff_eq_sub (nesting N),←sum_sdiff_eq_sub (nesting N),mul_sum]
  exact sum_congr rfl (fun z hz => by rw [layer hz])

#print axioms expansion
#print axioms limit
#print axioms next
end Arxiv.«2501.03234».ThetaHardyRawBinomial
