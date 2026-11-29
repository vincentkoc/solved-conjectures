import ThetaHardySignedTailQuarter
import ThetaHardySignedTailDisagreement
import ThetaHardyBandLocalization

/-! The large and small original Hardy rows each contribute one quarter of p log p in prime density. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardySignedTailSplit
open ThetaHardyThresholdSandwich ThetaHardySignedTailApproximation ThetaHardyBandLocalization
open ThetaHardyPrimeExceptionFilter

def high (p : ℕ) (t : ℝ) := signedRows p (above p (t*√(p:ℝ)))
def low (p : ℕ) (t : ℝ) := signedRows p (Ico 1 p \ above p (t*√(p:ℝ)))

lemma band_decomposition (p : ℕ) {a b : ℝ} (ab : a≤b) :
    inside p a b+high p b=high p a := by
  have sub : above p (b*√(p:ℝ))⊆above p (a*√(p:ℝ)) := by
    intro h bh
    exact mem_filter.mpr ⟨(mem_filter.mp bh).1,(mul_le_mul_of_nonneg_right ab (sqrt_nonneg _)).trans_lt (mem_filter.mp bh).2⟩
  have eq : rows p a b=above p (a*√(p:ℝ)) \ above p (b*√(p:ℝ)) := by
    apply Finset.ext
    intro h
    constructor
    · intro v
      obtain ⟨grid,lo,hi⟩ := mem_filter.mp v
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨grid,lo⟩,fun w => (not_lt.mpr hi) (mem_filter.mp w).2⟩
    · intro v
      obtain ⟨m,no⟩ := mem_sdiff.mp v
      obtain ⟨grid,lo⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨grid,lo,le_of_not_gt (fun hi => no (mem_filter.mpr ⟨grid,hi⟩))⟩
  unfold inside high signedRows
  rw [eq]
  exact sum_sdiff sub

lemma partition (p : ℕ) (t : ℝ) : low p t+high p t=(S p:ℝ) := by
  unfold low high signedRows S
  push_cast
  exact sum_sdiff ((filter_subset ..).trans (filter_subset ..))

theorem upper {t : ℝ} (ht : 0<t) : Tendsto (fun p : ℕ => high p t/((p:ℝ)*log p)) primes (𝓝 (1/4)) := by
  have raw := (ThetaHardySignedTailDisagreement.original odd top).add ThetaHardySignedTailQuarter.original
  rw [zero_add] at raw
  have five : Tendsto (fun p : ℕ => high p 5/((p:ℝ)*log p)) primes (𝓝 (1/4)) :=
    raw.congr fun p => by rw [←add_div];simp [high]
  rcases le_total t 5 with h|h
  · have lim := (cancellation ht h).add five
    rw [zero_add] at lim
    exact lim.congr fun p => by rw [←add_div,band_decomposition p h]
  · have lim := five.sub (cancellation (by norm_num : (0:ℝ)<5) h)
    rw [sub_zero] at lim
    exact lim.congr fun p => by rw [←sub_div,←band_decomposition p h,add_sub_cancel_left]

theorem lower {t : ℝ} (ht : 0<t) : Tendsto (fun p : ℕ => low p t/((p:ℝ)*log p)) primes (𝓝 (1/4)) := by
  have lim := total.sub (upper ht)
  norm_num at lim
  exact lim.congr fun p => by rw [←sub_div,←partition p t,add_sub_cancel_right]

def exceptional (t ε : ℝ) (p : ℕ) := ε≤|high p t/((p:ℝ)*log p)-1/4| ∨ ε≤|low p t/((p:ℝ)*log p)-1/4|

theorem exceptions {t ε : ℝ} (ht : 0<t) (he : 0<ε) : thin (exceptional t ε) :=
  union (ThetaHardyPrimeChargeLimits.exception_of_limit (upper ht) he)
    (ThetaHardyPrimeChargeLimits.exception_of_limit (lower ht) he)

end Arxiv.«2501.03234».ThetaHardySignedTailSplit
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailSplit.upper
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailSplit.lower
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailSplit.exceptions
