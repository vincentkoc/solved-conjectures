import Erdos478ManyReflectedWitnesses
import Erdos478OrbitMassError

/-! Counts and double-logarithmic cost at the same prime cutoff. -/
namespace Erdos478.ReflectedOrbit
open Finset Real Filter EffectiveResolvent
open scoped Classical

def witnessBudget (n d : ℕ) := 2^(n*(n+1)/d)

private theorem index_lt_ceiling (n L : ℕ) : n<orbitCeiling n L := by
  have hb : n≤(2*n+4)^38 := (show n≤2*n+4 by omega).trans (Nat.le_self_pow (by decide) _)
  have he := Nat.one_le_pow 2 (orbitDegree n) (orbitDegree_pos n)
  have hw := Nat.one_le_pow 2 (L+1) (Nat.succ_pos _)
  have h := Nat.mul_le_mul (Nat.mul_le_mul hb he) hw
  simp only [Nat.mul_one] at h
  exact h.trans_lt Nat.lt_two_pow_self

theorem orbit_bracket (d N X : ℕ) (base : orbitCeiling N (witnessBudget N d) ≤ X) :
    ∃ n≥N, orbitCeiling n (witnessBudget n d)≤X ∧
      X<orbitCeiling (n+1) (witnessBudget (n+1) d) := by
  let P := fun k => orbitCeiling k (witnessBudget k d)≤X
  let n := Nat.findGreatest P X
  have lower := (index_lt_ceiling N _).le.trans base
  have good : P n := Nat.findGreatest_spec lower base
  exact ⟨n,Nat.le_findGreatest lower base,good,lt_of_not_ge
    (Nat.findGreatest_is_greatest (P:=P) (show n<n+1 by omega) ((index_lt_ceiling n _).trans_le good))⟩

theorem count_reflected_cutoff {n d X : ℕ} (hn : 0<n)
    (h : orbitCeiling n (witnessBudget n d)≤X) :
    2^(witnessBudget n d) < ((range (X+1)).filter (CompleteEvenWitness n)).card := by
  apply (many_orbit_witnesses n _ hn).trans_le
  exact card_le_card (filter_subset_filter _ (range_mono (Nat.add_le_add_right h 1)))

private theorem budget_log (n d : ℕ) :
    log ((witnessBudget n d:ℝ)+1) ≤ ((n*(n+1)/d:ℕ)+1 : ℝ)*log 2 := by
  let q := n*(n+1)/d
  have hi : (2:ℕ)^q+1 ≤ 2^(q+1) := by
    rw [pow_succ]
    have := Nat.one_le_pow q 2 (by decide)
    omega
  have hh := log_le_log (by positivity : (0:ℝ)<((2:ℕ)^q+1:ℕ)) (Nat.cast_le.mpr hi : ((_ : ℕ):ℝ)≤_)
  push_cast at hh
  rw [log_pow] at hh
  push_cast at hh
  simpa [witnessBudget,q] using hh

theorem loglog_orbit_cutoff {X n d : ℕ} (hX : 1<X)
    (h : X≤orbitCeiling n (witnessBudget n d)) :
    2*log (log X) ≤ 76*log (2*(n:ℝ)+4)+4*log (orbitDegree n)+
      4*(((n*(n+1)/d:ℕ):ℝ)+1)*log 2 := by
  have hlog := loglog_two_pow hX h
  change log (log X) ≤ log (((2*n+4)^38*(orbitDegree n)^2*(witnessBudget n d+1)^2:ℕ):ℝ) at hlog
  push_cast at hlog
  have pos : 0<(orbitDegree n:ℝ) := by exact_mod_cast orbitDegree_pos n
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow] at hlog
  norm_num at hlog
  linarith only [hlog,budget_log n d]

#print axioms orbit_bracket
#print axioms count_reflected_cutoff
#print axioms loglog_orbit_cutoff
end Erdos478.ReflectedOrbit