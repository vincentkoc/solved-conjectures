import ThetaProgressionProjection
import ThetaHardyConductorProjection
import ThetaHardyAdditivePeriods

/-! Positive limiting weights and first moments of the finite unit cells in prime least squares. -/
noncomputable section
open Finset Filter Topology
namespace Arxiv.«2501.03234».ThetaRefittedUnitCells
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)
open ThetaProgressionProjection (select predictor)
open ThetaLevelCoefficients (centered)
open ThetaSpectralVariance (Mode)
open ThetaPeriodMeans (OnMod)

abbrev UnitCell (m : ℕ) := (ZMod m)ˣ
variable (m : ℕ) [NeZero m]

def good (f : ℕ → ℝ) (p : ℕ) := if p.Coprime m then f p else 0
def base (X : ℕ) := primeMean (good m (fun p => (centered p)^2)) X
def weight (X : ℕ) (u : UnitCell m) := primeMean (select u) X
def moment (X : ℕ) (u : UnitCell m) := primeMean (fun p => centered p*select u p) X
def mass (_ : UnitCell m) : ℝ := 1/(m.totient:ℝ)
def bias (u : UnitCell m) := predictor m (u:ZMod m).val/m.totient
def variance := ∑' u : Mode,u.mass

lemma eventually_good : ∀ᶠ p : ℕ in atTop,p.Prime → p.Coprime m := by
  filter_upwards [eventually_gt_atTop m] with p large prime
  exact prime.coprime_iff_not_dvd.mpr (fun dv => large.not_ge (Nat.le_of_dvd (NeZero.pos m) dv))

theorem restrict_mean {f : ℕ → ℝ} {v : ℝ} (lim : Tendsto (primeMean f) atTop (𝓝 v)) :
    Tendsto (primeMean (good m f)) atTop (𝓝 v) := by
  apply ThetaHardyAdditivePeriods.replace _ lim
  filter_upwards [eventually_good m] with p h pr
  simp only [good,if_pos (h pr)]

theorem limits (hAP : ProgressionMangoldt) :
    Tendsto (base m) atTop (𝓝 variance) ∧
    (∀ u,Tendsto (fun X => weight m X u) atTop (𝓝 (mass m u))) ∧
    (∀ u,Tendsto (fun X => moment m X u) atTop (𝓝 (bias m u))) := by
  refine ⟨restrict_mean m (ThetaHardyConductorProjection.variance hAP),?_,fun u => ThetaProgressionProjection.select_mean u hAP⟩
  intro u
  have per : OnMod m (select u) := fun n => by simp [select,ZMod.natCast_mod]
  have lim := ThetaNaturalPrimeMeans.periodic_prime_mean hAP per
  simpa [weight,mass,ThetaConditionalRows.unitMean,select,ZMod.natCast_zmod_val,Units.val_inj] using lim

lemma selected_sum (p : ℕ) (f : UnitCell m → ℝ) :
    (∑ u,select u p*f u)=if h : p.Coprime m then f (ZMod.unitOfCoprime p h) else 0 := by
  classical
  by_cases h : p.Coprime m
  · let v := ZMod.unitOfCoprime p h
    have e (u : UnitCell m) : (p:ZMod m)=(u:ZMod m) ↔ v=u := by change (v:ZMod m)=(u:ZMod m) ↔ _;exact Units.val_inj
    simp [select,e,h,v,ite_mul]
  · have e (u : UnitCell m) : ¬(p:ZMod m)=(u:ZMod m) := fun eq => h ((ZMod.isUnit_iff_coprime p m).mp (eq.symm ▸ u.isUnit))
    simp [select,e,h]

omit [NeZero m] in
lemma at_cell {g : ℕ → ℝ} (hg : OnMod m g) {p : ℕ} (h : p.Coprime m) :
    g ((ZMod.unitOfCoprime p h:UnitCell m):ZMod m).val=g p := by
  change g (p:ZMod m).val=g p
  rw [ZMod.val_natCast,hg p]

end Arxiv.«2501.03234».ThetaRefittedUnitCells
#print axioms Arxiv.«2501.03234».ThetaRefittedUnitCells.limits
