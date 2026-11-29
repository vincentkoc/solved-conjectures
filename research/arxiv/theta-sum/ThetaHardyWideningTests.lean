import ThetaHardyBandLocalization

/-! Fixed exponential bands with shrinking absolute tolerances for both signs and the original complement. -/
noncomputable section
open Real Filter Topology Finset
namespace Arxiv.«2501.03234».ThetaHardyWideningTests
open ThetaHardyCriticalBand ThetaHardyPrimeExceptionFilter ThetaHardyQuarterLabels
open ThetaHardyBandLocalization

def lower (k : ℕ) := exp (-(k:ℝ))
def upper (k : ℕ) := exp (k:ℝ)
def tol (k : ℕ) : ℝ := 1/((k:ℝ)+1)
def signedMass (k p : ℕ) (neg : Bool) :=
  band p (fun h => signValue neg*(S' h p:ℝ)) (lower k) (upper k)/((p:ℝ)*log p)
def complement (k p : ℕ) := outside p (lower k) (upper k)/((p:ℝ)*log p)
def good (k p : ℕ) := (∀ neg : Bool,|signedMass k p neg-k/π^2|<tol k) ∧ |complement k p-1/2|<tol k

lemma test (k : ℕ) : thin (fun p => ¬good k p) := by
  have ha : 0<lower k := exp_pos _
  have ab : lower k≤upper k := exp_le_exp.mpr (neg_le_self (Nat.cast_nonneg k))
  have eps : 0<tol k := by unfold tol;positivity
  have mass (neg : Bool) : Tendsto (fun p => signedMass k p neg) primes (𝓝 ((k:ℝ)/π^2)) := by
    have h := each_sign ha ab neg
    have eq : (1/(2*π^2))*log (upper k/lower k)=(k:ℝ)/π^2 := by
      unfold upper lower
      rw [log_div (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp]
      ring
    rw [eq] at h
    exact h
  have first := (univ : Finset Bool).eventually_all.mpr (fun s _ => (Metric.tendsto_nhds.mp (mass s)) _ eps)
  have rest := (Metric.tendsto_nhds.mp (surviving ha ab)) _ eps
  change ∀ᶠ p in primes,good k p
  filter_upwards [first,rest] with p m c
  exact ⟨fun s => by simpa only [Real.dist_eq] using m s (mem_univ s),by simpa only [complement,Real.dist_eq] using c⟩

end Arxiv.«2501.03234».ThetaHardyWideningTests
#print axioms Arxiv.«2501.03234».ThetaHardyWideningTests.test
