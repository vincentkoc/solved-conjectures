import ThetaHardyPowerHeightCharge
import ThetaHardyPowerHeightIndex
import ThetaHardyPowerHeightTop
import ThetaHardySignedTailUniform

/-! The signed leading term of the canonical Hardy rows at each power height from the square root to p. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyPowerHeightSplit
open ThetaHardySignedTailApproximation ThetaHardyThresholdSandwich ThetaHardyPrimeExceptionFilter
open ThetaHardySignedTailSplit (high low)
open ThetaHardyPowerHeightIndex (index)

def upper (p : ℕ) (α t : ℝ) := signedRows p (above p (t*(p:ℝ)^α))
def lower (p : ℕ) (α t : ℝ) := signedRows p (Ico 1 p \ above p (t*(p:ℝ)^α))

lemma partition (p : ℕ) (α t : ℝ) : lower p α t+upper p α t=(S p:ℝ) := by
  unfold lower upper signedRows S
  push_cast
  exact sum_sdiff ((filter_subset ..).trans (filter_subset ..))

theorem curve {a b α : ℝ} (ha : 0<a) (ab : a≤b) (half : 1/2≤α) (one : α≤1)
    {t : ℕ → ℝ} (range : ∀ p,t p∈Set.Icc a b) :
    Tendsto (fun p : ℕ => upper p α (t p)/((p:ℝ)*log p)) primes (𝓝 ((1-α)/2)) := by
  let y (p : ℕ) := t p*(p:ℝ)^α
  have lo : ∀ᶠ p : ℕ in primes,a*(p:ℝ)^α≤y p := Eventually.of_forall fun p =>
    mul_le_mul_of_nonneg_right (range p).1 (rpow_nonneg (Nat.cast_nonneg _) _)
  have hi : ∀ᶠ p : ℕ in primes,y p≤b*(p:ℝ)^α := Eventually.of_forall fun p =>
    mul_le_mul_of_nonneg_right (range p).2 (rpow_nonneg (Nat.cast_nonneg _) _)
  rcases eq_or_lt_of_le one with rfl|sub
  · norm_num only [sub_self,zero_div]
    apply ThetaHardyPowerHeightTop.original ha
    exact Eventually.of_forall fun p => by simpa only [rpow_one] using mul_le_mul_of_nonneg_right (range p).1 (Nat.cast_nonneg (α:=ℝ) p)
  rcases eq_or_lt_of_le half with rfl|super
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    have good : ∀ᶠ p : ℕ in primes,¬ThetaHardySignedTailUniform.exceptional a b ε p :=
      show thin (fun p => ¬¬ThetaHardySignedTailUniform.exceptional a b ε p) from
        mono (ThetaHardySignedTailUniform.original ha he) (fun _ _ h => Classical.not_not.mp h)
    filter_upwards [good] with p h
    have claim := lt_of_not_ge (fun big => h ⟨t p,range p,Or.inl big⟩)
    rw [Real.dist_eq]
    norm_num only [show (1-(1/2:ℝ))/2=1/4 by norm_num]
    simpa only [upper,high,sqrt_eq_rpow] using claim
  let H p := index p (y p)
  have W := ThetaHardyPowerHeightIndex.bounds top ha (ha.trans_le ab) sub lo hi
  exact ThetaHardyPowerHeightCharge.original (a:=1/(2*b)) (b:=1/a) (β:=1-α)
    (by have := ha.trans_le ab; positivity) (by positivity) (by linarith) (by linarith)
    (H:=H) (W.mono (fun _ h => h.1)) (W.mono (fun _ h => h.2.1)) (W.mono (fun _ h => h.2.2))

theorem complement {a b α : ℝ} (ha : 0<a) (ab : a≤b) (half : 1/2≤α) (one : α≤1)
    {t : ℕ → ℝ} (range : ∀ p,t p∈Set.Icc a b) :
    Tendsto (fun p : ℕ => lower p α (t p)/((p:ℝ)*log p)) primes (𝓝 (α/2)) := by
  have Z := ThetaHardyBandLocalization.total.sub (curve ha ab half one range)
  rw [show (1:ℝ)/2-(1-α)/2=α/2 by ring] at Z
  exact Z.congr fun p => by rw [←sub_div,←partition p α (t p),add_sub_cancel_right]

end Arxiv.«2501.03234».ThetaHardyPowerHeightSplit
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightSplit.curve
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightSplit.complement
