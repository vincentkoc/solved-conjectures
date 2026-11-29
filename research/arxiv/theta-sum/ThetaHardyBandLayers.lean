import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! An exact finite layer-cake identity with open lower endpoint and closed upper endpoint. -/
noncomputable section
open Finset MeasureTheory Set
namespace Arxiv.«2501.03234».ThetaHardyBandLayers

def step (v x : ℝ) : ℝ := if x<v then 1 else 0

lemma step_anti (v : ℝ) : Antitone (step v) := by
  intro a b ab
  unfold step
  split_ifs <;> linarith

lemma length {a b : ℝ} (ab : a≤b) (v : ℝ) :
    ∫ x in a..b,step v x = max (min b v-a) 0 := by
  have id : step v=(Iio v).indicator (fun _ : ℝ => (1:ℝ)) := by
    funext x
    simp [step,Set.indicator_apply]
  rw [id,intervalIntegral.integral_of_le ab,integral_Ioc_eq_integral_Ioo,
    setIntegral_indicator measurableSet_Iio,Ioo_inter_Iio,setIntegral_const,Real.volume_real_Ioo]
  simp

lemma single {a b : ℝ} (ab : a≤b) (v : ℝ) :
    (if a<v ∧ v≤b then v else 0)=a*step v a-b*step v b+∫ x in a..b,step v x := by
  rw [length ab]
  unfold step
  rcases le_or_gt v a with low|lo
  · have hi := low.trans ab
    simp [min_eq_right hi,max_eq_right (sub_nonpos.mpr low),not_lt.mpr low,not_lt.mpr hi]
  rcases le_or_gt v b with mid|hi
  · simp [min_eq_right mid,max_eq_left (sub_nonneg.mpr lo.le),lo,mid,not_lt.mpr mid]
  · simp [min_eq_left hi.le,max_eq_left (sub_nonneg.mpr ab),lo,hi,not_le.mpr hi]

variable {α : Type*}
def tally (A : Finset α) (f : α → ℝ) (x : ℝ) := ∑ h∈A,step (f h) x
def weight (A : Finset α) (f : α → ℝ) (a b : ℝ) := ∑ h∈A,if a<f h ∧ f h≤b then f h else 0

theorem identity (A : Finset α) (f : α → ℝ) {a b : ℝ} (ab : a≤b) :
    weight A f a b=a*tally A f a-b*tally A f b+∫ x in a..b,tally A f x := by
  unfold weight tally
  rw [intervalIntegral.integral_finsetSum (fun h _ => (step_anti (f h)).intervalIntegrable),
    mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  exact sum_congr rfl fun h _ => single ab (f h)

theorem count (A : Finset α) (f : α → ℝ) (x : ℝ) :
    tally A f x=((A.filter fun h => x<f h).card:ℝ) := by
  simp [tally,step,Finset.sum_boole]

end Arxiv.«2501.03234».ThetaHardyBandLayers
#print axioms Arxiv.«2501.03234».ThetaHardyBandLayers.identity
#print axioms Arxiv.«2501.03234».ThetaHardyBandLayers.count
