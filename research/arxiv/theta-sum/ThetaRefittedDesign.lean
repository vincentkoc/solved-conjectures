import ThetaRefittedUnitCells
import ThetaRefittedQuadraticRisk

/-! The sample and population quadratic forms agree with the ordinary prime risk on unit cells. -/
noncomputable section
open Finset Filter Topology
namespace Arxiv.«2501.03234».ThetaRefittedDesign
open ThetaRefittedQuadraticRisk (loss)
open ThetaRefittedUnitCells (UnitCell good base weight moment mass bias variance)
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)
open ThetaProgressionProjection (select)
open ThetaLevelCoefficients (centered)
open ThetaPeriodMeans (OnMod)

variable (m : ℕ) [NeZero m]
def vector (g : ℕ → ℝ) (u : UnitCell m) := g (u:ZMod m).val

lemma expand {g : ℕ → ℝ} (hg : OnMod m g) (p : ℕ) :
    good m (fun n => (centered n-g n)^2) p=good m (fun n => (centered n)^2) p+
      ∑ u,select u p*((vector m g u)^2-2*centered p*vector m g u) := by
  rw [ThetaRefittedUnitCells.selected_sum]
  by_cases h : p.Coprime m
  · simp only [good,if_pos h,dif_pos h,vector,ThetaRefittedUnitCells.at_cell m hg h]
    ring
  · simp only [good,if_neg h,dif_neg h,zero_add]

theorem sample {g : ℕ → ℝ} (hg : OnMod m g) (X : ℕ) :
    primeMean (good m (fun p => (centered p-g p)^2)) X=
      loss (base m X) (weight m X) (moment m X) (vector m g) := by
  classical
  unfold loss base weight moment primeMean
  simp_rw [expand m hg]
  rw [sum_add_distrib,add_div]
  congr 1
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro u _
  have point (p : ℕ) : select u p*((vector m g u)^2-2*centered p*vector m g u)=
      select u p*(vector m g u)^2-(centered p*select u p)*(2*vector m g u) := by ring
  simp_rw [point]
  rw [sum_sub_distrib,←sum_mul,←sum_mul]
  ring

theorem sample_le {g : ℕ → ℝ} (hg : OnMod m g) (X : ℕ) :
    loss (base m X) (weight m X) (moment m X) (vector m g)≤primeMean (fun p => (centered p-g p)^2) X := by
  rw [←sample m hg X]
  unfold primeMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro p _
  change (if p.Coprime m then (centered p-g p)^2 else 0)≤(centered p-g p)^2
  split
  · exact le_rfl
  · exact sq_nonneg _

theorem population {g : ℕ → ℝ} (hg : OnMod m g) {v : ℝ}
    (lim : Tendsto (primeMean (fun p => (centered p-g p)^2)) atTop (𝓝 v))
    (hAP : ProgressionMangoldt) : loss variance (mass m) (bias m) (vector m g)=v := by
  obtain ⟨a,w,b⟩ := ThetaRefittedUnitCells.limits m hAP
  let f := vector m g
  have s := tendsto_finsetSum univ (fun i _ => ((w i).mul_const ((f i)^2)).sub (((b i).const_mul 2).mul_const (f i)))
  have eq := (a.add s).congr (fun X => (sample m hg X).symm)
  exact tendsto_nhds_unique eq (ThetaRefittedUnitCells.restrict_mean m lim)

end Arxiv.«2501.03234».ThetaRefittedDesign
#print axioms Arxiv.«2501.03234».ThetaRefittedDesign.sample
#print axioms Arxiv.«2501.03234».ThetaRefittedDesign.population
