import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! One common multiple for all integers below a bound supported on a prescribed prime set. -/
namespace Arxiv.«2501.03234».ThetaPrimeSupportEnvelope
open Finset Real
noncomputable section

def envelope (P : Finset ℕ) (p : ℕ) := ∏ q∈P,q^(Nat.log q p)

theorem positive {P : Finset ℕ} (hP : ∀ q∈P,q.Prime) (p : ℕ) : 0<envelope P p := by
  exact prod_pos (fun q hq => Nat.pow_pos (hP q hq).pos)

theorem captures {P : Finset ℕ} {u p : ℕ} (hu : 0<u) (hp : u≤ p)
    (hs : u.primeFactors⊆P) : u∣envelope P p := by
  have hb (q : ℕ) (hq : q∈u.primeFactors) : u.factorization q≤Nat.log q p := by
    apply (Nat.le_log_iff_pow_le (Nat.prime_of_mem_primeFactors hq).one_lt (by omega)).mpr
    exact (Nat.le_of_dvd hu (Nat.ordProj_dvd u q)).trans hp
  calc u = ∏ q∈u.primeFactors,q^u.factorization q := Nat.prod_primeFactors_pow_factorization hu.ne'
       _ ∣ ∏ q∈u.primeFactors,q^(Nat.log q p) := prod_dvd_prod_of_dvd _ _ (fun q hq => pow_dvd_pow _ (hb q hq))
       _ ∣ _ := prod_dvd_prod_of_subset _ _ _ hs

theorem log_bound {P : Finset ℕ} (hP : ∀ q∈P,q.Prime) {p : ℕ} (hp : 0<p) :
    log (envelope P p:ℝ)≤P.card*log (p:ℝ) := by
  dsimp [envelope]
  rw [Nat.cast_prod,log_prod (fun q hq => Nat.cast_ne_zero.mpr (pow_ne_zero _ (hP q hq).ne_zero))]
  calc _ ≤ ∑ _q∈P,log (p:ℝ) := by
         apply sum_le_sum;intro q hq
         exact log_le_log (by exact_mod_cast Nat.pow_pos (hP q hq).pos) (by exact_mod_cast Nat.pow_log_le_self q hp.ne')
       _ = _ := by simp

#print axioms captures
#print axioms log_bound
end
end Arxiv.«2501.03234».ThetaPrimeSupportEnvelope
