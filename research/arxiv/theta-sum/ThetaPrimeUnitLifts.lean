import ThetaPrimeUnitNeighborhoods
import Mathlib.Data.Nat.Prime.Factorial

/-! Lifts of primes to profinite units agree with each fixed residue once the prime is large enough. -/
noncomputable section
open Filter Topology
namespace Arxiv.«2501.03234».ThetaPrimeUnitLifts
open ThetaProfiniteUnits ThetaPrimeUnitNeighborhoods ThetaHardyPowerFunction ThetaHardyPowerPeriods
open ThetaSignedHardyPower

local instance (n : ℕ) : NeZero n.factorial := ⟨(Nat.factorial_pos _).ne'⟩

def point (p : ℕ) : G :=
  if hp : p.Prime then (projection_surjective (p-1) (ZMod.unitOfCoprime p
    (hp.coprime_factorial_of_lt (by have := hp.two_le;omega : p-1<p)))).choose else 1

theorem fixed {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n<p) : address (point p) n=p%n.factorial := by
  have h : n≤p-1 := by omega
  have k := (projection_surjective (p-1) (ZMod.unitOfCoprime p
    (hp.coprime_factorial_of_lt (by omega : p-1<p)))).choose_spec
  have e : address (point p) (p-1)=p%(p-1).factorial := by
    rw [address,point,dif_pos hp,k,ZMod.coe_unitOfCoprime,ZMod.val_natCast]
  rw [← ThetaPrimeUnitNeighborhoods.compatible (point p) h,e,Nat.mod_mod_of_dvd p (Nat.factorial_dvd_factorial h)]

theorem approximates {d : ℝ} (hd : 0<d) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → |moment p d-mark d (point p)|<ε := by
  obtain ⟨K,hK⟩ := ThetaHardyPowerPeriods.uniform hd (half_pos he)
  obtain ⟨H,h₁,h₂,h₃⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop K).and
    (ThetaHardyPowerFunction.uniform hd (half_pos he)))).exists
  filter_upwards [hK H h₂ h₁,eventually_gt_atTop H,eventually_gt_atTop 2] with p hp hH ht prime
  have hv := hp prime (prime.eq_two_or_odd.resolve_left (by omega))
  have h := h₃ (point p)
  change |mark d (point p)-periodic H d (address (point p) H)|<ε/2 at h
  rw [fixed prime hH,ThetaHardyPowerPrimeLaw.factorial_period H d] at h
  exact (abs_sub_le (moment p d) (periodic H d p) (mark d (point p))).trans_lt
    (by rw [abs_sub_comm (periodic H d p)];linarith)

#print axioms fixed
#print axioms approximates
end Arxiv.«2501.03234».ThetaPrimeUnitLifts
