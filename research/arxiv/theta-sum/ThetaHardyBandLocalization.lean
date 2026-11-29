import ThetaHardyCriticalBand
import ThetaPrimeAsymptotic

/-! Deleting a fixed band of large rows preserves the leading original theta sum in prime density. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyBandLocalization
open ThetaSignedRowRemainder (evenRows)
open ThetaHardyCriticalBand ThetaHardyPrimeExceptionFilter ThetaHardyQuarterLabels
open ThetaPrimeAsymptotic ThetaPrimeDensity

def rows (p : ℕ) (a b : ℝ) := (evenRows p).filter fun h =>
  a*√(p:ℝ)< |(S' h p:ℝ)| ∧ |(S' h p:ℝ)|≤b*√(p:ℝ)

def inside (p : ℕ) (a b : ℝ) := ∑ h∈rows p a b,(S' h p:ℝ)
def outside (p : ℕ) (a b : ℝ) := ∑ h∈Ico 1 p \ rows p a b,(S' h p:ℝ)

lemma reconstruct (p : ℕ) (a b : ℝ) : outside p a b+inside p a b=(S p:ℝ) := by
  have sub : rows p a b⊆Ico 1 p := (filter_subset ..).trans (filter_subset ..)
  unfold inside outside S
  push_cast
  exact sum_sdiff sub

lemma signs (p : ℕ) {a b : ℝ} (ha : 0≤a) :
    inside p a b=band p (fun h => signValue false*(S' h p:ℝ)) a b-
      band p (fun h => signValue true*(S' h p:ℝ)) a b := by
  unfold inside band rows
  rw [sum_filter,←sum_sub_distrib]
  apply sum_congr rfl
  intro h _
  have yp := mul_nonneg ha (sqrt_nonneg (p:ℝ))
  simp only [signValue,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]
  by_cases pos : 0≤(S' h p:ℝ)
  · rw [abs_of_nonneg pos]
    have no : ¬a*√(p:ℝ)< -(S' h p:ℝ) := by linarith
    simp [no]
  · push Not at pos
    rw [abs_of_neg pos]
    have no : ¬a*√(p:ℝ)<(S' h p:ℝ) := by linarith
    simp [no]
    split_ifs <;> simp

theorem cancellation {a b : ℝ} (ha : 0<a) (ab : a≤b) :
    Tendsto (fun p : ℕ => inside p a b/((p:ℝ)*log p)) primes (𝓝 0) := by
  have z := (each_sign ha ab false).sub (each_sign ha ab true)
  rw [sub_self] at z
  exact z.congr fun p => by rw [←sub_div,←signs p ha.le]

lemma total : Tendsto (fun p : ℕ => (S p:ℝ)/((p:ℝ)*log p)) primes (𝓝 (1/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  change thin (fun p : ℕ => ¬dist ((S p:ℝ)/((p:ℝ)*log p)) (1/2)<ε)
  have eq (X : ℕ) : primeSet (fun p : ℕ => ¬dist ((S p:ℝ)/((p:ℝ)*log p)) (1/2)<ε) X=deviations ε X := by
    ext p
    rw [ThetaHardyPrimeExceptionFilter.mem,deviation_mem,Real.dist_eq,not_lt]
  simpa only [thin,eq] using prime_asymptotic_exception_bound he

theorem surviving {a b : ℝ} (ha : 0<a) (ab : a≤b) :
    Tendsto (fun p : ℕ => outside p a b/((p:ℝ)*log p)) primes (𝓝 (1/2)) := by
  have L := total.sub (cancellation ha ab)
  rw [sub_zero] at L
  exact L.congr fun p => by rw [←sub_div,←reconstruct p a b,add_sub_cancel_right]

theorem exceptions {a b ε : ℝ} (ha : 0<a) (ab : a≤b) (he : 0<ε) :
    thin (fun p => ε≤|outside p a b/((p:ℝ)*log p)-1/2|) :=
  ThetaHardyPrimeChargeLimits.exception_of_limit (surviving ha ab) he

end Arxiv.«2501.03234».ThetaHardyBandLocalization
#print axioms Arxiv.«2501.03234».ThetaHardyBandLocalization.cancellation
#print axioms Arxiv.«2501.03234».ThetaHardyBandLocalization.surviving
#print axioms Arxiv.«2501.03234».ThetaHardyBandLocalization.exceptions
