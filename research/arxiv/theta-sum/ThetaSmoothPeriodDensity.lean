import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

/-! An elementary bound for the unit-density cost of a period supported on small primes. -/
namespace Arxiv.«2501.03234».ThetaSmoothPeriodDensity
open Finset Real
noncomputable section

def primes (k : ℕ) := (2^k).primesLE
def shell (k : ℕ) := primes (k+1) \ primes k
def reciprocal (k : ℕ) := ∑ p∈primes k,1/((p:ℝ)-1)

private theorem subset (k : ℕ) : primes k⊆primes (k+1) := by
  intro p hp
  obtain ⟨h,hp'⟩ := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨h.trans (by rw [pow_succ];omega),hp'⟩

private theorem endpoints {k p : ℕ} (hp : p∈shell k) : 2^k<p ∧ p∈primes (k+1) := by
  obtain ⟨hh,hn⟩ := mem_sdiff.mp hp
  exact ⟨lt_of_not_ge (fun h => hn (Nat.mem_primesLE.mpr ⟨h,(Nat.mem_primesLE.mp hh).2⟩)),hh⟩

theorem shell_count (k : ℕ) : ((shell k).card:ℝ)*k≤4*(2:ℝ)^k := by
  have h₂ : 0<log 2 := log_pos (by norm_num)
  have H : ((shell k).card:ℝ)*((k:ℝ)*log 2)≤∑ p∈primes (k+1),log (p:ℝ) := calc
    _ = ∑ _p∈shell k,(k:ℝ)*log 2 := by simp
    _ ≤ ∑ p∈shell k,log (p:ℝ) := by
      apply sum_le_sum
      intro p hp
      rw [←log_pow]
      exact log_le_log (by positivity) (by exact_mod_cast (endpoints hp).1.le)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun p hp => (endpoints hp).2)
      (fun p hp _ => log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))
  rw [primes,←Chebyshev.theta_eq_sum_primesLE_log] at H
  have G := H.trans (Chebyshev.theta_le_log4_mul_x (by positivity))
  rw [show (4:ℝ)=2^2 by norm_num,log_pow] at G
  push_cast at G
  rw [pow_succ] at G
  apply (mul_le_mul_iff_left₀ h₂).mp
  linarith only [G]

theorem increment {k : ℕ} (hk : 0<k) : reciprocal (k+1)≤reciprocal k+4/k := by
  have hs : ∑ p∈shell k,1/((p:ℝ)-1) ≤ (shell k).card/(2:ℝ)^k := calc
    _ ≤ ∑ _p∈shell k,1/(2:ℝ)^k := by
      apply sum_le_sum
      intro p hp
      apply one_div_le_one_div_of_le (by positivity)
      have h : (2:ℝ)^k+1≤p := by exact_mod_cast (endpoints hp).1
      linarith
    _ = _ := by simp [div_eq_mul_inv]
  have H := shell_count k
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hdiv : (shell k).card/(2:ℝ)^k≤4/k := (div_le_div_iff₀ (by positivity) hk').mpr H
  have E := sum_sdiff (f:=fun p : ℕ => 1/((p:ℝ)-1)) (subset k)
  change (∑ p∈shell k,1/((p:ℝ)-1))+reciprocal k=reciprocal (k+1) at E
  linarith only [E,hs.trans hdiv]

theorem reciprocal_le (k : ℕ) : reciprocal (k+1)≤1+4*(harmonic k:ℝ) := by
  induction k with
  | zero =>
    have h : primes 1={2} := by decide
    norm_num [reciprocal,h,harmonic_zero]
  | succ k ih =>
    apply (increment (Nat.succ_pos k)).trans
    rw [harmonic_succ]
    push_cast
    simp only [div_eq_mul_inv]
    linarith only [ih]

#print axioms shell_count
#print axioms reciprocal_le
end
end Arxiv.«2501.03234».ThetaSmoothPeriodDensity
