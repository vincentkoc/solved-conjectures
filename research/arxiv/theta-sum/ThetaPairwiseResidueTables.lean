import ThetaHardyAdditivePeriods
import Mathlib.NumberTheory.Chebyshev

/-! Fourier support of sums of arbitrary tables on pairs of bounded residue coordinates. -/
noncomputable section
open Finset Complex DirichletCharacter
namespace Arxiv.«2501.03234».ThetaPairwiseResidueTables
open ThetaPeriodMeans (OnMod)
open ThetaVarianceExhaustion (transform)

def pairs (h : ℕ) := Icc 1 h ×ˢ Icc 1 h
def joint (z : ℕ × ℕ) := Nat.lcm z.1 z.2
def covers (h q : ℕ) : Prop := ∃ z∈pairs h,q∣joint z
def model (h : ℕ) (g : (ℕ × ℕ) → ℕ → ℝ) (p : ℕ) := ∑ z∈pairs h,g z p
def periodic (h : ℕ) (g : (ℕ × ℕ) → ℕ → ℝ) := ∀ z∈pairs h,OnMod (joint z) (g z)
abbrev level := Nat.lcmUpto
local instance (h : ℕ) : NeZero (level h) := ⟨Nat.lcmUpto_ne_zero _⟩

lemma joint_positive {h : ℕ} {z : ℕ × ℕ} (hz : z∈pairs h) : 0<joint z :=
  Nat.lcm_pos (mem_Icc.mp (mem_product.mp hz).1).1 (mem_Icc.mp (mem_product.mp hz).2).1

lemma joint_dvd {h : ℕ} {z : ℕ × ℕ} (hz : z∈pairs h) : joint z∣level h :=
  Nat.lcm_dvd (dvd_lcm (f:=id) (mem_product.mp hz).1) (dvd_lcm (f:=id) (mem_product.mp hz).2)

theorem on_mod {h : ℕ} {g : (ℕ × ℕ) → ℕ → ℝ} (hg : periodic h g) : OnMod (level h) (model h g) := by
  intro p
  exact sum_congr rfl (fun z m => ThetaPeriodMeans.onMod_lift (joint_dvd m) (hg z m) p)

theorem support {h : ℕ} {g : (ℕ × ℕ) → ℕ → ℝ} (hg : periodic h g) (χ : DirichletCharacter ℂ (level h))
    (miss : ¬covers h χ.conductor) : transform (level h) (model h g) χ=0 := by
  classical
  have e : transform (level h) (model h g) χ=∑ z∈pairs h,transform (level h) (g z) χ := by
    unfold transform model
    simp only [ofReal_sum,sum_mul,←sum_div]
    rw [sum_comm]
  rw [e]
  exact sum_eq_zero (fun z m => ThetaHardyAdditivePeriods.vanishes (joint_dvd m) (joint_positive m)
    χ (fun d => miss ⟨z,m,d⟩) (hg z m))

end Arxiv.«2501.03234».ThetaPairwiseResidueTables
#print axioms Arxiv.«2501.03234».ThetaPairwiseResidueTables.support
