import ThetaHardyPowerHeightSplit

/-! The signed contribution of a logarithmic height interval is proportional to its exponent length. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyPowerHeightBands
open ThetaHardyPowerHeightSplit ThetaHardyPrimeExceptionFilter ThetaHardyThresholdSandwich ThetaHardySignedTailApproximation
open ThetaSignedRowRemainder (evenRows)

def band (p : ℕ) (u v s t : ℝ) := signedRows p ((evenRows p).filter fun h =>
  s*(p:ℝ)^u< |(S' h p:ℝ)| ∧ |(S' h p:ℝ)|≤t*(p:ℝ)^v)

lemma decompose (p : ℕ) {u v s t : ℝ} (ordered : s*(p:ℝ)^u≤t*(p:ℝ)^v) :
    band p u v s t+upper p v t=upper p u s := by
  let A := above p (s*(p:ℝ)^u)
  let B := above p (t*(p:ℝ)^v)
  have sub : B⊆A := fun h m => mem_filter.mpr ⟨(mem_filter.mp m).1,ordered.trans_lt (mem_filter.mp m).2⟩
  have eq : ((evenRows p).filter fun h => s*(p:ℝ)^u< |(S' h p:ℝ)| ∧ |(S' h p:ℝ)|≤t*(p:ℝ)^v)=A \ B := by
    apply Finset.ext
    intro h
    constructor
    · intro m
      obtain ⟨grid,l,r⟩ := mem_filter.mp m
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨grid,l⟩,fun z => (not_lt.mpr r) (mem_filter.mp z).2⟩
    · intro m
      obtain ⟨l,no⟩ := mem_sdiff.mp m
      obtain ⟨grid,lo⟩ := mem_filter.mp l
      exact mem_filter.mpr ⟨grid,lo,le_of_not_gt (fun hi => no (mem_filter.mpr ⟨grid,hi⟩))⟩
  rw [band,eq]
  exact sum_sdiff sub

lemma order {a b u v : ℝ} (a₀ : 0<a) (uv : u<v) :
    ∀ᶠ p : ℕ in atTop,b*(p:ℝ)^u≤a*(p:ℝ)^v := by
  have G := (tendsto_rpow_atTop (sub_pos.mpr uv)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [G.eventually_gt_atTop (b/a),eventually_gt_atTop 0] with p g pp
  have hp : (0:ℝ)<p := Nat.cast_pos.mpr pp
  change b/a<(p:ℝ)^(v-u) at g
  have h := mul_le_mul_of_nonneg_right ((div_lt_iff₀ a₀).mp g).le (rpow_nonneg hp.le u)
  calc
    _ ≤ ((p:ℝ)^(v-u)*a)*(p:ℝ)^u := h
    _ = a*(p:ℝ)^v := by rw [mul_comm _ a,mul_assoc,←rpow_add hp,sub_add_cancel]

end Arxiv.«2501.03234».ThetaHardyPowerHeightBands
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightBands.decompose
