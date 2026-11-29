import ThetaHardyPowerHeightUniform
import ThetaHardyPowerHeightBands

/-! Positive signed mass in every fixed logarithmic interval between square-root and linear height. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyPowerHeightLaw
open ThetaHardyPowerHeightSplit ThetaHardyPowerHeightBands ThetaHardyPrimeExceptionFilter

def exceptional (a b u v ε : ℝ) (p : ℕ) := ∃ s∈Set.Icc a b,∃ t∈Set.Icc a b,
    ε≤|band p u v s t/((p:ℝ)*log p)-(v-u)/2|

theorem original {a b u v ε : ℝ} (ha : 0<a) (ab : a≤b) (half : 1/2≤u) (uv : u<v) (one : v≤1) (he : 0<ε) :
    thin (exceptional a b u v ε) := by
  have ep : 0<ε/2 := half_pos he
  have bounds {w : ℝ} (wl : 1/2≤w) (wh : w≤1) :
      ∀ᶠ p : ℕ in primes,¬ThetaHardyPowerHeightUniform.exceptional a b w (ε/2) p :=
    show thin (fun p => ¬¬ThetaHardyPowerHeightUniform.exceptional a b w (ε/2) p) from
      mono (ThetaHardyPowerHeightUniform.original ha ab wl wh ep) (fun _ _ h => Classical.not_not.mp h)
  have good : ∀ᶠ p : ℕ in primes,¬exceptional a b u v ε p := by
    filter_upwards [bounds half (uv.le.trans one),bounds (half.trans uv.le) one,top.eventually (order (b:=b) ha uv)]
      with p left right ord
    rintro ⟨s,sm,t,tm,wrong⟩
    have X := lt_of_not_ge (fun h => left ⟨s,sm,Or.inl h⟩)
    have Y := lt_of_not_ge (fun h => right ⟨t,tm,Or.inl h⟩)
    have sep := (mul_le_mul_of_nonneg_right sm.2 (rpow_nonneg (Nat.cast_nonneg p) u)).trans
      (ord.trans (mul_le_mul_of_nonneg_right tm.1 (rpow_nonneg (Nat.cast_nonneg p) v)))
    have D := congrArg (fun z : ℝ => z/((p:ℝ)*log p)) (decompose p sep)
    simp only [add_div] at D
    rw [abs_lt] at X Y
    rw [le_abs] at wrong
    rcases wrong with h|h <;> linarith
  exact mono (show thin (fun p => ¬¬exceptional a b u v ε p) from good) (fun _ _ h => not_not_intro h)

theorem progression {a b u v ε : ℝ} (ha : 0<a) (ab : a≤b) (half : 1/2≤u) (uv : u<v) (one : v≤1) (he : 0<ε) :
    Summable (ThetaPrimeProgressions.primeRecip (exceptional a b u v ε)) ∧
    ∀ (q : ℕ) [NeZero q] (r : ZMod q),IsUnit r → ¬Summable
      (ThetaPrimeProgressions.primeRecip (fun p => (p:ZMod q)=r ∧ ¬exceptional a b u v ε p)) := by
  have sum := ThetaPrimeProgressions.summable_primeRecip_of_count _ (original ha ab half uv one he)
  exact ⟨sum,fun _ _ _ hr => ThetaHardyCentralBand.progression sum hr⟩

end Arxiv.«2501.03234».ThetaHardyPowerHeightLaw
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightLaw.original
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightLaw.progression
