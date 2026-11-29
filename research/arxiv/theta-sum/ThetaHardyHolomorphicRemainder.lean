import ThetaHardyMellinKernel

/-! The centered profile is holomorphic on a half-plane crossing the critical exponent. -/
noncomputable section
open Filter Topology Set Real Complex
namespace Arxiv.«2501.03234».ThetaHardyHolomorphicRemainder
open ThetaHardyProfileMajorants ThetaHardyEndpointDenominators ThetaHardyEndpointPowerSaving
open ThetaHardyMellinKernel ThetaProfiniteUnits

def piece (x : G) (n : ℕ) (z : ℂ) := kernel n z*(remainder n x:ℂ)
def continuation (x : G) (z : ℂ) := (endpoint x:ℂ)+∑' n,piece x n z
def domain := {z : ℂ | -saving < z.re}
lemma domain_open : IsOpen domain := isOpen_lt continuous_const Complex.continuous_re

lemma major {x : G} (q : ℚ) (B : ℝ) (n : ℕ) (z : ℂ) (ha : (q:ℝ) ≤ z.re) (hb : ‖z‖ ≤ B) :
    ‖piece x n z‖ ≤ ((Real.exp B+2)*B)*envelope q n x := by
  rw [piece,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (estimate ha hb n) (abs_nonneg _)).trans_eq (by unfold envelope frequency;ring)

lemma summable {x : G} (hx : regular x) {z : ℂ} (hz : z∈domain) : Summable (fun n => ‖piece x n z‖) := by
  obtain ⟨q,hq,hz'⟩ := exists_rat_btwn (show -saving < z.re from hz)
  apply ((hx q hq).mul_left ((Real.exp ‖z‖+2)*‖z‖)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  exact major q _ n z hz'.le le_rfl

theorem analytic {x : G} (hx : regular x) : AnalyticOnNhd ℂ (continuation x) domain := by
  apply DifferentiableOn.analyticOnNhd _ domain_open
  intro z hz
  obtain ⟨q,hq,hqz⟩ := exists_rat_btwn (show -saving < z.re from hz)
  let B := ‖z‖+1
  let U := {w : ℂ | (q:ℝ) < w.re} ∩ {w : ℂ | ‖w‖ < B}
  have o : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have zU : z∈U := ⟨hqz,by dsimp [B];linarith⟩
  have ht := Complex.differentiableOn_tsum_of_summable_norm (F:=piece x) (U:=U)
    ((hx q hq).mul_left ((Real.exp B+2)*B))
    (fun n => ((holomorphic n).mul_const (remainder n x:ℂ)).differentiableOn)
    o (fun n w hw => major q B n w hw.1.le hw.2.le)
  exact ((differentiableAt_const (endpoint x:ℂ)).add (ht.differentiableAt (o.mem_nhds zU))).differentiableWithinAt

theorem at_zero (x : G) : continuation x 0=endpoint x := by simp [continuation,piece,kernel,mode]

#print axioms summable
#print axioms analytic
#print axioms at_zero
end Arxiv.«2501.03234».ThetaHardyHolomorphicRemainder
