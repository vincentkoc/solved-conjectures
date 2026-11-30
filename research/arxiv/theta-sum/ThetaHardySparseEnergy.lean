import ThetaHardySparseLowRows
import ThetaPrimeLaw

/-! Mean-square estimates for the three terms of the moving cutoff comparison. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardySparseEnergy
open ThetaNaturalPrimeMeans ThetaPrimeLaw

def energy (f : ℕ → ℝ) (X : ℕ) := primeMean (fun p => (f p)^2) X

lemma nonneg (f : ℕ → ℝ) (X : ℕ) : 0≤energy f X :=
  div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

lemma mul_mean (c : ℝ) (f : ℕ → ℝ) (X : ℕ) :
    primeMean (fun p => c*f p) X=c*primeMean f X := by
  rw [primeMean,primeMean,←mul_sum,mul_div_assoc]

lemma three (f g h : ℕ → ℝ) (X : ℕ) :
    energy (fun p => f p+g p-h p) X≤3*(energy f X+energy g X+energy h X) := by
  have step (p : ℕ) : (f p+g p-h p)^2≤3*((f p)^2+(g p)^2+(h p)^2) := by
    nlinarith only [sq_nonneg (f p-g p),sq_nonneg (g p+h p),sq_nonneg (f p+h p)]
  apply (mean_mono step X).trans_eq
  rw [mul_mean,mean_add,mean_add]
  rfl

lemma small {f : ℕ → ℝ} {z : ℝ} (pos : 0<z)
    (bound : ∀ᶠ p : ℕ in atTop,p.Prime → (f p)^2≤z) :
    ∀ᶠ X : ℕ in atTop,energy f X≤2*z := by
  let e (p : ℕ) := max ((f p)^2-z) 0
  have lim : Tendsto (primeMean e) atTop (𝓝 0) := by
    apply prime_mean_of_convergence
    intro ε he
    filter_upwards [bound] with p b hp
    simpa [e,max_eq_right (sub_nonpos.mpr (b hp))] using he
  have growth := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  filter_upwards [lim.eventually_le_const pos,growth.eventually_gt_atTop 0] with X h posX
  have point (p : ℕ) : (f p)^2≤e p+z := by dsimp [e];linarith only [le_max_left ((f p)^2-z) 0]
  have m := mean_mono point X
  rw [mean_add] at m
  have const : primeMean (fun _ => z) X=z := by
    change 0<(X.primeCounting:ℝ) at posX
    simp only [primeMean,sum_const,nsmul_eq_mul,Nat.primesLE_card_eq_primeCounting]
    field_simp
  rw [const] at m
  unfold energy
  linarith

end Arxiv.«2501.03234».ThetaHardySparseEnergy
#print axioms Arxiv.«2501.03234».ThetaHardySparseEnergy.small
