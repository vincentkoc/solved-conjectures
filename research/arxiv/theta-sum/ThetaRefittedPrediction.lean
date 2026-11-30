import ThetaRefittedResidueRisk

/-! Stability of fitted additive predictions in every unit residue class. -/
noncomputable section
open Finset Filter Topology
namespace Arxiv.«2501.03234».ThetaRefittedPrediction
open ThetaHardyAdditivePeriods (bank periodic)
open ThetaHardyAdditiveRisk (component)
open ThetaHardyConductorProjection (omitted)
open ThetaRefittedResidueRisk (risk fitted)
open ThetaRefittedUnitCells (weight mass UnitCell)
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)
open ThetaLevelCoefficients (centered)
open ThetaProgressionProjection (select)
local instance (h : ℕ) : NeZero h.factorial := ⟨(Nat.factorial_pos _).ne'⟩

def middle (g k : ℕ → ℕ → ℝ) (d p : ℕ) := (g d p+k d p)/2
def gap (h X : ℕ) (g k : ℕ → ℕ → ℝ) := primeMean (fun p => (bank h g p-bank h k p)^2) X

lemma periodic_middle {g k : ℕ → ℕ → ℝ} {h : ℕ} (hg : periodic h g) (hk : periodic h k) :
    periodic h (middle g k) := by
  intro d m p
  simp only [middle,hg d m p,hk d m p]

lemma parallelogram (h X : ℕ) (g k : ℕ → ℕ → ℝ) :
    gap h X g k=2*risk h X g+2*risk h X k-4*risk h X (middle g k) := by
  have mid (p : ℕ) : bank h (middle g k) p=(bank h g p+bank h k p)/2 := by
    simp only [bank,middle,←sum_div,sum_add_distrib]
  have scalar (p : ℕ) : (bank h g p-bank h k p)^2=
      2*(centered p-bank h g p)^2+2*(centered p-bank h k p)^2-4*(centered p-bank h (middle g k) p)^2 := by
    rw [mid];ring
  unfold gap risk primeMean
  simp_rw [scalar]
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum]
  ring

theorem training {h : ℕ} (hAP : ProgressionMangoldt) {g : ℕ → ℕ → ℕ → ℝ}
    (per : ∀ X,periodic h (g X)) (near : Tendsto (fun X => risk h X (g X)-fitted h X) atTop (𝓝 0)) :
    Tendsto (fun X => gap h X (g X) (component h)) atTop (𝓝 0) := by
  have fit := ThetaRefittedResidueRisk.original h hAP
  have fixed := (ThetaHardyOptimalResidues.attained h hAP).sub fit
  change Tendsto (fun X => risk h X (component h)-fitted h X) atTop (𝓝 (omitted h-omitted h)) at fixed
  rw [sub_self] at fixed
  have upper := (near.const_mul 2).add (fixed.const_mul 2)
  simp only [mul_zero,zero_add] at upper
  apply squeeze_zero (fun X => div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)) _ upper
  intro X
  let mid := middle (g X) (component h)
  have le : fitted h X≤risk h X mid := csInf_le (ThetaRefittedResidueRisk.bounded h X)
    ⟨mid,periodic_middle (per X) (ThetaHardyAdditiveRisk.component_period h),rfl⟩
  change gap h X (g X) (component h)≤_
  rw [parallelogram]
  change 2*risk h X (g X)+2*risk h X (component h)-4*risk h X mid≤
      2*(risk h X (g X)-fitted h X)+2*(risk h X (component h)-fitted h X)
  linarith

lemma cell_bound {h : ℕ} {g k : ℕ → ℕ → ℝ} (hg : periodic h g) (hk : periodic h k)
    (X : ℕ) (u : UnitCell h.factorial) :
    weight h.factorial X u*(bank h g (u:ZMod h.factorial).val-bank h k (u:ZMod h.factorial).val)^2≤gap h X g k := by
  let d := (bank h g (u:ZMod h.factorial).val-bank h k (u:ZMod h.factorial).val)^2
  have point (p : ℕ) : select u p*d≤(bank h g p-bank h k p)^2 := by
    by_cases e : (p:ZMod h.factorial)=(u:ZMod h.factorial)
    · have v := congrArg ZMod.val e
      rw [ZMod.val_natCast] at v
      simp only [select,if_pos e,one_mul,d,←v,ThetaHardyAdditivePeriods.on_mod hg p,ThetaHardyAdditivePeriods.on_mod hk p,le_refl]
    · simp only [select,if_neg e,zero_mul,sq_nonneg]
  have bound := ThetaPrimeLaw.mean_mono point X
  simpa only [primeMean,weight,gap,←sum_mul,div_mul_eq_mul_div] using bound

theorem uniform {h : ℕ} (hAP : ProgressionMangoldt) {g : ℕ → ℕ → ℕ → ℝ}
    (per : ∀ X,periodic h (g X)) (near : Tendsto (fun X => risk h X (g X)-fitted h X) atTop (𝓝 0))
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop,∀ p,p.Coprime h.factorial → |bank h (g X) p-bank h (component h) p|<ε := by
  let m := h.factorial
  have lim := training hAP per near
  have fixed := ThetaHardyAdditiveRisk.component_period h
  have W := (ThetaRefittedUnitCells.limits m hAP).2.1
  have positive : 0<1/(m.totient:ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.factorial_pos _)))
  have all : ∀ᶠ X : ℕ in atTop,∀ u : UnitCell m,(1/(m.totient:ℝ))/2<weight m X u :=
    eventually_all.mpr (fun u => (W u).eventually_const_lt (show (1/(m.totient:ℝ))/2< mass m u from half_lt_self positive))
  have e : 0<(1/(m.totient:ℝ))/2*ε^2 := mul_pos (half_pos positive) (sq_pos_of_pos he)
  filter_upwards [all,lim.eventually_lt_const e] with X weights small
  intro p hprime
  let u := ZMod.unitOfCoprime p hprime
  have bound := cell_bound (per X) fixed X u
  have e1 := ThetaRefittedUnitCells.at_cell m (ThetaHardyAdditivePeriods.on_mod (per X)) hprime
  have e2 := ThetaRefittedUnitCells.at_cell m (ThetaHardyAdditivePeriods.on_mod fixed) hprime
  change weight m X u*(bank h (g X) (u:ZMod m).val-bank h (component h) (u:ZMod m).val)^2≤_ at bound
  rw [e1,e2] at bound
  have V := (mul_le_mul_of_nonneg_right (weights u).le (sq_nonneg (bank h (g X) p-bank h (component h) p))).trans bound
  have lt := (mul_lt_mul_iff_right₀ (half_pos positive)).mp (V.trans_lt small)
  nlinarith only [lt,sq_abs (bank h (g X) p-bank h (component h) p),he,abs_nonneg (bank h (g X) p-bank h (component h) p)]

end Arxiv.«2501.03234».ThetaRefittedPrediction
#print axioms Arxiv.«2501.03234».ThetaRefittedPrediction.training
#print axioms Arxiv.«2501.03234».ThetaRefittedPrediction.uniform
