import ThetaHardyWedgeCounts
import ThetaHardyPeriodEndpoint

/-! Complete second moments of signed reciprocal hyperbola windows. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyLabelMoment
open ThetaPeriodMeans ThetaRowCorrelations ThetaPrimeSieve

def weighted (Q H n : ℕ) := low Q (fun d => H/d) (fun _ => 1) n

lemma moduli_one : moduli 1={1} := by simp [moduli]

lemma sieve_one (n : ℕ) : weight 1 n=1 := by
  simp [weight,normalizer,moduli_one,ramanujan]

theorem weighted_complete : ∃ C : ℝ,0≤C ∧ ∀ Q H P : ℕ,0<P →
    (∀ d∈Icc 2 Q,d∣P) → mean P (fun n => (weighted Q H n)^2)≤C := by
  obtain ⟨C,hC,k⟩ := low_complete
  refine ⟨C,hC,?_⟩
  intro Q H P hP hd
  have h := k Q 1 P (by decide) hP hd (by simpa [moduli_one]) (fun d => H/d) (fun _ => 1)
    1 (by norm_num) (by simp)
  simpa only [weighted,sieve_one,one_mul,normalizer,moduli_one,sum_singleton,Nat.totient_one,
    Nat.cast_one,inv_one,one_pow] using h

def unweighted (Q H n : ℕ) := ∑ d∈Icc 2 Q,∑ u∈range (H/d),(wave n d (u+1):ℝ)

end Arxiv.«2501.03234».ThetaHardyLabelMoment
#print axioms Arxiv.«2501.03234».ThetaHardyLabelMoment.weighted_complete
