import ThetaHardyEndpointPowerSaving
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Almost-sure summable majorants for the continuation of the centered Mellin profiles. -/
noncomputable section
open Filter Topology MeasureTheory Real
open scoped ENNReal
namespace Arxiv.«2501.03234».ThetaHardyProfileMajorants
open ThetaProfiniteUnits ThetaHardyEndpointRows ThetaHardyHyperbolicEndpoint ThetaHardyEndpointDenominators
open ThetaHardyEndpointPowerSaving

def remainder (n : ℕ) (x : G) := cutoff (n+1) x-endpoint x
def envelope (a : ℝ) (n : ℕ) (x : G) := ((n:ℝ)+1)^(-1-a)*|remainder n x|
def regular (x : G) : Prop := ∀ q : ℚ, -saving < (q:ℝ) → Summable (fun n => envelope q n x)

theorem fixed {a : ℝ} (ha : -saving < a) : ∀ᵐ x ∂haar,Summable (fun n => envelope a n x) := by
  obtain ⟨D,hD,HD⟩ := power_saving
  let W n := ((n:ℝ)+1)^(-1-a)
  let v (n : ℕ) : H := W n • (cutoff (n+1)-endpoint)
  have nonneg (n : ℕ) : 0 ≤ W n := rpow_nonneg (by positivity) _
  have sum : Summable (fun n => ‖v n‖) := by
    have S := (Real.summable_nat_rpow.mpr (by linarith only [ha] : -1-a-saving < -1)).comp_injective
      (i:=fun n : ℕ => n+1) (by intro x y h;simpa using h)
    apply (S.mul_left D).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    change ‖W n • (cutoff (n+1)-endpoint)‖ ≤ D*(↑(n+1):ℝ)^(-1-a-saving)
    rw [norm_smul,Real.norm_of_nonneg (nonneg _)]
    apply (mul_le_mul_of_nonneg_left (HD (n+1) (Nat.succ_pos _)) (nonneg _)).trans_eq
    rw [show -1-a-saving=(-1-a)+(-saving) by ring,rpow_add (by positivity : (0:ℝ)<↑(n+1))]
    simp only [W,Nat.cast_add,Nat.cast_one]
    ring
  have h : ∀ᵐ x ∂haar, Summable (fun n => ‖v n x‖) := by
    apply summable_norm_of_tsum_eLpNorm_ne_top (p:=2) (by norm_num) (fun n => Lp.aestronglyMeasurable (v n))
    simpa [Lp.enorm_def] using (tsum_enorm_ne_top_iff_summable_norm.mpr sum)
  filter_upwards [h,ae_all_iff.mpr (fun n : ℕ => (Lp.coeFn_smul (W n) (cutoff (n+1)-endpoint)).and
    (Lp.coeFn_sub (cutoff (n+1)) endpoint))] with x hx hy
  apply hx.congr
  intro n
  have eq : v n x=W n*remainder n x := (hy n).1.trans (congrArg (fun y : ℝ => W n*y) (hy n).2)
  rw [eq,Real.norm_eq_abs,abs_mul,abs_of_nonneg (nonneg n)]
  rfl

theorem almost_all : ∀ᵐ x ∂haar,regular x := by
  apply ae_all_iff.mpr
  intro q
  by_cases h : -saving < (q:ℝ)
  · exact (fixed h).mono fun x hx _ => hx
  · exact Eventually.of_forall fun _ hq => (h hq).elim

#print axioms fixed
#print axioms almost_all
end Arxiv.«2501.03234».ThetaHardyProfileMajorants
