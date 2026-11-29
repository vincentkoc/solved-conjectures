import ThetaHardyCutoffEnergy

/-! Cubic variation of the residual along all product cutoffs, weighted at any exponent below 2/99. -/
noncomputable section
open Finset Filter Topology Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyCutoffVariation
open ThetaHardyProductIncrements ThetaHardyCutoffEnergy ThetaHardyEndpointPowerSaving ThetaProfiniteUnits

lemma cube (s t : ℝ) : abs (|s|^3-|t|^3)≤2*|s-t| * (s^2+t^2) := by
  have e : |s|^3-|t|^3=(|s|-|t|)*(|s|^2+|s| * |t|+|t|^2) := by ring
  have nn : 0≤|s|^2+|s| * |t|+|t|^2 := by positivity
  rw [e,abs_mul,abs_of_nonneg nn]
  have b := mul_le_mul (abs_abs_sub_abs_le_abs_sub s t)
    (show |s|^2+|s| * |t|+|t|^2≤2*(s^2+t^2) by
      nlinarith only [sq_nonneg (|s|-|t|),sq_abs s,sq_abs t,sq_nonneg s,sq_nonneg t]) nn (abs_nonneg _)
  linarith only [b]

def exponent (b : ℝ) := (2*saving-3*b)/2
def index (b : ℝ) := 3*b+(-1+exponent b)
def val (n : ℕ) (x : G) := |err (n+1) x|^3
def scale (b : ℝ) (n : ℕ) := (↑(n+1):ℝ)^(3*b)

lemma admissible {b : ℝ} (h : 3*b<2*saving) : index b-2*saving < -1 := by
  dsimp [index,exponent];linarith

theorem step {b : ℝ} (hb : 0<b) (h : 3*b<2*saving) : ∃ C : ℝ,0<C ∧ ∀ n x,
    scale b n*|val (n+1) x-val n x|≤C*cost (index b) n x := by
  have ep : 0<exponent b := by unfold exponent;linarith
  have en : -1+exponent b≤0 := by dsimp [exponent,saving] at *;linarith
  obtain ⟨A,hA,H⟩ := power ep
  refine ⟨2*A,by positivity,?_⟩
  intro n x
  have np : (0:ℝ)<↑(n+1) := by positivity
  have d : |err (n+2) x-err (n+1) x|≤A*(↑(n+1):ℝ)^(-1+exponent b) := by
    rw [err,err,sub_sub_sub_cancel_right]
    exact (H (n+1) x).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos np
      (by exact_mod_cast Nat.le_succ (n+1)) en) hA.le)
  have c := (cube (err (n+2) x) (err (n+1) x)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ)≤2))
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  apply (mul_le_mul_of_nonneg_left c (rpow_nonneg np.le (3*b))).trans_eq
  rw [cost,index,rpow_add np (3*b) (-1+exponent b)]
  ring

#print axioms cube
#print axioms step
end Arxiv.«2501.03234».ThetaHardyCutoffVariation
