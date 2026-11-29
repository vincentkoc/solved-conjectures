import HosoyaHistogramPrimeClasses
import HosoyaShiftedGcdTruncation
import Mathlib.Data.Nat.Periodic

/-! Exact finite residue models for the factorial-clipped gcd. -/
namespace Arxiv.«2211.10788».ShiftedGcdLaw
open Finset Filter Topology CunninghamChain.PrimeSeedSieve ElliottHalberstamConjecture
noncomputable section

def model (j c r d : ℕ) : Histogram := residueLaw (period j.factorial) (clipped j.factorial c r d)

theorem finite_residue_approximation (bv : BombieriVinogradov) (M : ℕ) (positive : 0<M) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ x : ℕ in atTop, ∀ c r d,
      ‖empirical x (clipped M c r d)-residueLaw (period M) (clipped M c r d)‖<ε := by
  have mp := period_pos positive
  have err := (fixed_discrepancy bv mp).const_mul (2*((period M).totient:ℝ))
  rw [mul_zero] at err
  filter_upwards [err.eventually_lt_const ep,eventually_ge_atTop 2] with x sm hx
  intro c r d
  have xp : x.primeCounting≠0 := fun h => by have := Nat.primeCounting_eq_zero_iff.mp h;omega
  have b := histogram_residue_bound x _ mp xp (clipped M c r d)
  simp only [(clipped_periodic positive c r d).map_mod_nat] at b
  exact b.trans_lt (by simpa only [←mul_div_assoc] using sm)

theorem clipped_approximation (bv : BombieriVinogradov) (j : ℕ) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ x : ℕ in atTop, ∀ c r d,
      ‖empirical x (clipped j.factorial c r d)-model j c r d‖<ε :=
  finite_residue_approximation bv j.factorial (Nat.factorial_pos j) ep

theorem model_norm (j c r d : ℕ) : ‖model j c r d‖=1 := by
  apply histogram_norm
  exact card_pos.mp ((reduced_card _).symm ▸ Nat.totient_pos.mpr (period_pos (Nat.factorial_pos j)))

theorem model_nonneg (j c r d k : ℕ) : 0 ≤ model j c r d k := by
  simp only [model,residueLaw,histogram_val]
  positivity

#print axioms clipped_approximation
#print axioms model_norm
end
end Arxiv.«2211.10788».ShiftedGcdLaw
