import ThetaHardyHeightScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The size and logarithm of a rounded power cutoff along an arbitrary growing scale. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyPowerHeightFloor

def cut (x c β : ℝ) : ℕ := ⌊c*x^β⌋₊

theorem scales {ι : Type*} {l : Filter ι} {x : ι → ℝ} (X : Tendsto x l atTop)
    {c β : ℝ} (hc : 0<c) (hb : 0<β) :
    Tendsto (fun i => cut (x i) c β) l atTop ∧
    Tendsto (fun i => (cut (x i) c β:ℝ)/(x i)^β) l (𝓝 c) ∧
    Tendsto (fun i => log (cut (x i) c β:ℝ)/log (x i)) l (𝓝 β) := by
  have Z := (tendsto_rpow_atTop hb).comp X
  have Y := Z.const_mul_atTop hc
  have G := tendsto_nat_floor_atTop.comp Y
  have F := ((tendsto_nat_floor_div_atTop (R:=ℝ)).comp Y).mul_const c
  rw [one_mul] at F
  have r : Tendsto (fun i => (cut (x i) c β:ℝ)/(x i)^β) l (𝓝 c) := by
    apply F.congr
    intro i
    change (cut (x i) c β:ℝ)/(c*(x i)^β)*c=_
    field_simp [hc.ne']
  refine ⟨G,r,?_⟩
  have U := (r.log hc.ne').div_atTop (tendsto_log_atTop.comp X)
  have V := U.add_const β
  rw [zero_add] at V
  apply V.congr'
  filter_upwards [X.eventually_gt_atTop 1,G.eventually_gt_atTop 0] with i xi h
  change 0<cut (x i) c β at h
  have pos : 0<x i := by linarith
  change log ((cut (x i) c β:ℝ)/x i^β)/log (x i)+β=_
  rw [log_div (Nat.cast_ne_zero.mpr h.ne') (rpow_pos_of_pos pos _).ne',log_rpow pos]
  field_simp [(log_pos xi).ne']
  <;> ring

theorem below_root {ι : Type*} {l : Filter ι} {x : ι → ℝ} (X : Tendsto x l atTop)
    {c β : ℝ} (hc : 0<c) (hb : 0<β) (half : β<1/2) :
    Tendsto (fun i => (cut (x i) c β:ℝ)/√(x i)) l (𝓝 0) := by
  have z := (scales X hc hb).2.1.mul ((tendsto_rpow_neg_atTop (sub_pos.mpr half)).comp X)
  rw [mul_zero] at z
  apply z.congr'
  filter_upwards [X.eventually_gt_atTop 0] with i xp
  change (cut (x i) c β:ℝ)/x i^β*x i^(-(1/2-β))=_
  rw [show -(1/2-β)=β-1/2 by ring,rpow_sub xp,sqrt_eq_rpow]
  field_simp [(rpow_pos_of_pos xp β).ne']

end Arxiv.«2501.03234».ThetaHardyPowerHeightFloor
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightFloor.scales
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightFloor.below_root
