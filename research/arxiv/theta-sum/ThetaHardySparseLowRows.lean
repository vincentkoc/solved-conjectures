import ThetaHardySparsePrimeTail
import ThetaCharacterCoefficient

/-! A fixed finite group of reciprocal denominator rows has the same uniform limit in the two models. -/
noncomputable section
open Real Finset Filter Topology
namespace Arxiv.«2501.03234».ThetaHardySparseLowRows
open ThetaRowCorrelations ThetaConditionalRows ThetaPrimeTailTransfer ThetaPeriodMeans
open ThetaReciprocalInversion ThetaReciprocalBlocks ThetaPrimeMeanSquare
open ThetaHardyUniformPrimeMoment (lowerRows)

def scale : ℝ := 8/π^2

def limitRow (d n : ℕ) := if hd : 1<d then Classical.choose (cauchySeq_tendsto_of_complete (row_cauchy hd n)) else 0

lemma full {d : ℕ} (h : 1<d) (n : ℕ) : Tendsto (fun K => row d K n) atTop (𝓝 (limitRow d n)) := by
  simpa only [limitRow,dif_pos h] using Classical.choose_spec (cauchySeq_tendsto_of_complete (row_cauchy h n))

def base (T n : ℕ) := ∑ d∈Icc 2 T,(1/(d:ℝ))*limitRow d n

lemma hyperbola (T n : ℕ) : Tendsto (fun H => lowerRows T H n) atTop (𝓝 (base T n)) := by
  apply Tendsto.congr' _ ((tendsto_finsetSum _ (fun d (hd : d∈Icc 2 T) => ((full (mem_Icc.mp hd).1 n).comp
    (tendsto_atTop.mpr (fun b => (eventually_ge_atTop (b*d)).mono (fun a h => (Nat.le_div_iff_mul_le (by have := (mem_Icc.mp hd).1;omega)).mpr h)))).const_mul (1/(d:ℝ)))))
  filter_upwards [eventually_ge_atTop T] with H t
  unfold lowerRows low
  apply sum_congr rfl
  intro d mem
  simp only [Function.comp_apply,if_pos ((mem_Icc.mp mem).2.trans t)]

lemma cone (T n : ℕ) : Tendsto (fun V => scale*model T V n) atTop (𝓝 (base T n)) := by
  have term (d : ℕ) (hd : d∈Icc 2 T) : Tendsto
      (fun V => scale*(commonWeight (2*V^52) d/d)*row d (coneWindow (coneWidth V) d) n)
      atTop (𝓝 ((1/(d:ℝ))*limitRow d n)) := by
    have pos := (mem_Icc.mp hd).1
    have G : Tendsto (fun V => coneWindow (coneWidth V) d) atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [eventually_ge_atTop (b+3)] with V q
      have le := Nat.le_mul_of_pos_right (coneWidth V) (show 0<d by omega)
      simp only [coneWindow,if_neg (by omega : d≠1)]
      unfold coneWidth at *
      omega
    have u := (((ThetaCharacterCoefficient.commonWeight_limit (d:=d) (by omega)).div_const (d:ℝ)).const_mul scale).mul ((full pos n).comp G)
    have z : scale*(π^2/8/(d:ℝ))=1/d := by unfold scale;field_simp [pi_ne_zero]
    rwa [z] at u
  have sum := tendsto_finsetSum _ term
  apply sum.congr
  intro V
  unfold model low
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  ring

theorem uniform (T : ℕ) {ε : ℝ} (he : 0<ε) : ∀ᶠ V : ℕ in atTop,∀ᶠ H : ℕ in atTop,∀ n : ℕ,
    |scale*model T V n-lowerRows T H n|≤ε := by
  let P := T.factorial
  have hd : ∀ d∈Icc 2 T,Odd d → d∣P := fun d m _ => Nat.dvd_factorial (by have := (mem_Icc.mp m).1;omega) (mem_Icc.mp m).2
  have c := (eventually_all_finset (range P)).mpr (fun n _ => Metric.tendsto_nhds.mp (cone T n) (ε/2) (half_pos he))
  have h := (eventually_all_finset (range P)).mpr (fun n _ => Metric.tendsto_nhds.mp (hyperbola T n) (ε/2) (half_pos he))
  filter_upwards [c] with V v
  filter_upwards [h] with H w n
  let q := n%P
  have mem : q∈range P := mem_range.mpr (Nat.mod_lt _ (Nat.factorial_pos _))
  have left := v q mem
  have right := w q mem
  rw [Real.dist_eq] at left right
  have M : OnMod P (model T V) := low_onMod hd _ _
  have R : OnMod P (lowerRows T H) := low_onMod hd _ _
  rw [←M n,←R n]
  apply (abs_sub_le (scale*model T V q) (base T q) (lowerRows T H q)).trans
  rw [abs_sub_comm (base T q)]
  linarith only [left,right]

end Arxiv.«2501.03234».ThetaHardySparseLowRows
#print axioms Arxiv.«2501.03234».ThetaHardySparseLowRows.uniform
