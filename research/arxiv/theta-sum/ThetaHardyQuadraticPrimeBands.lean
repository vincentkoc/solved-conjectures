import ThetaHardySpecialDoubleResidues
import ThetaHardyDyadicSupportFrequencies

/-! Prime frequencies of signed Hardy moments near the two exact quadratic coefficients. -/
noncomputable section
open Filter Topology Real Set
namespace Arxiv.«2501.03234».ThetaHardyQuadraticPrimeBands
open ThetaHardySpecialDoubleResidues ThetaHardyPowerFunction ThetaHardyPowerReflection ThetaProfiniteUnits
open ThetaHardyDyadicSupportFrequencies ThetaNaturalPrimeMeans ThetaHardyDegreeFrequencies

def band (d c ε : ℝ) := Ioo ((c-ε)/d^2) ((c+ε)/d^2)

lemma band_iff {d c ε t : ℝ} (hd : 0<d) : t∈band d c ε ↔ |d^2*t-c|<ε := by
  unfold band
  rw [mem_Ioo,div_lt_iff₀ (sq_pos_of_pos hd),lt_div_iff₀ (sq_pos_of_pos hd),abs_lt]
  constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith only [h,j,mul_comm t (d^2)]

lemma classes (hAP : ProgressionMangoldt) {x : G} {c : ℝ}
    (hx : Tendsto (fun d : ℝ => d^2*mark d x) (𝓝[>] 0) (𝓝 c)) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ D : ℝ,0<D ∧ ∀ {k r : ℕ},r.Coprime (2^k) → r<2^k →
      Tendsto (frequency (2^k) r d (band d c ε)) atTop (𝓝 D) := by
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp hx ε hε] with d hd hit
  change 0<d at hd
  have ord : (c-ε)/d^2<(c+ε)/d^2 := (div_lt_div_iff_of_pos_right (sq_pos_of_pos hd)).mpr (by linarith)
  apply open_frequency hAP hd isOpen_Ioo _ ((band_iff hd).mpr (by simpa [Real.dist_eq] using hit) : mark d x∈band d c ε)
  rw [frontier_Ioo ord]
  exact (countable_singleton _).insert _

theorem original (hAP : ProgressionMangoldt) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ A B : ℝ,0<A ∧ 0<B ∧ ∀ {k r : ℕ}, r.Coprime (2^k) → r<2^k →
      Tendsto (frequency (2^k) r d (band d constant ε)) atTop (𝓝 A) ∧
      Tendsto (frequency (2^k) r d (band d (-constant) ε)) atTop (𝓝 B) := by
  filter_upwards [classes hAP positive hε,classes hAP negative hε] with d h₁ h₂
  obtain ⟨A,ha,hA⟩ := h₁
  obtain ⟨B,hb,hB⟩ := h₂
  exact ⟨A,B,ha,hb,fun hr hl => ⟨hA hr hl,hB hr hl⟩⟩

#print axioms classes
#print axioms original
end Arxiv.«2501.03234».ThetaHardyQuadraticPrimeBands
