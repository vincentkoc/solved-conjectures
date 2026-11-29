import ThetaHardyBetaCells

/-! Two-sided finite beta bounds for the positive product-cutoff envelope. -/
noncomputable section
open Finset Filter Topology MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaHardyBetaEnvelope
open ThetaHardyEndpointWeights ThetaHardyBinomialWeights ThetaHardyEndpointBlocks ThetaHardyBetaMass ThetaHardyBetaCells

def envelope (k : ℕ) (d b : ℝ) (N : ℕ) := ∑ n∈Ico 1 N,step k d n*(n:ℝ)^(-b)
def area (j : ℕ) (d b : ℝ) (N : ℕ) := ∫ u in multiplier d N..1,integrand j (b/d) u

theorem sandwich {b d : ℝ} (hb : 0<b) (hd : 0<d) (j : ℕ) {N : ℕ} (hn : 1≤N) :
    area j d b N≤envelope (j+1) d b N ∧ envelope (j+1) d b N≤2^b*area j d b N := by
  induction N,hn using Nat.le_induction with
  | base => simp [area,envelope,one_multiplier]
  | succ n hn ih =>
    let I := ∫ u in multiplier d (n+1)..multiplier d n,integrand j (b/d) u
    have C := continuous_kernel j (div_pos hb hd)
    have add : area j d b (n+1)=I+area j d b n :=
      (intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable ..) (C.intervalIntegrable ..)).symm
    have E : envelope (j+1) d b (n+1)=envelope (j+1) d b n+step (j+1) d n*(n:ℝ)^(-b) := sum_Ico_succ_top hn _
    obtain ⟨lo,hi⟩ := cell hb hd j hn
    change I≤_ at lo
    change _≤2^b*I at hi
    rw [E,add,mul_add]
    constructor <;> linarith only [ih.1,ih.2,lo,hi]

theorem bound {b d : ℝ} (hb : 0<b) (hd : 0<d) {k N : ℕ} (hk : 0<k) (hn : 0<N) :
    envelope k d b N≤2^b*mass k (b/d) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply (sandwich hb hd j hn).2.trans (mul_le_mul_of_nonneg_left _ (rpow_nonneg (by norm_num : (0:ℝ)≤2) b))
  have C := continuous_kernel j (div_pos hb hd)
  have lp : 0≤ multiplier d N := by unfold multiplier;positivity
  have hi := ThetaHardyEndpointBlocks.bound hd.le hn
  have add := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (C.intervalIntegrable 0 (multiplier d N))
    (C.intervalIntegrable (multiplier d N) 1)
  have pos : 0≤∫ u in 0..multiplier d N,integrand j (b/d) u :=
    intervalIntegral.integral_nonneg lp (fun u hu => nn j (b/d) ⟨hu.1,hu.2.trans hi⟩)
  rw [evaluate (div_pos hb hd)] at add
  unfold area
  linarith only [pos,add]

#print axioms sandwich
#print axioms bound
end Arxiv.«2501.03234».ThetaHardyBetaEnvelope
