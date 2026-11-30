import HosoyaDivergentResidueSieve
import HosoyaPrimeCandidateFilter

/-! Polynomial-size prime tests leave fewer than every fixed power of the interval length. -/
namespace Arxiv.«2211.10788».HosoyaLargerSieve
open Finset Filter Real HosoyaDetectorSieve
open scoped Topology Classical
noncomputable section

def powerCutoff (α : ℝ) (X : ℕ) := ⌊(X:ℝ)^α⌋₊

theorem power_cutoff_tends {α : ℝ} (positive : 0<α) :
    Tendsto (powerCutoff α) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop positive).comp tendsto_natCast_atTop_atTop)

private theorem log_cutoff {t : ℝ} (tp : 0<t) {X : ℕ} (xp : 0<X) (size : 2≤powerCutoff t X) :
    log X≤(2/t)*log (powerCutoff t X) := by
  let Q := powerCutoff t X
  have q : (2:ℝ)≤Q := by exact_mod_cast size
  have floor : (X:ℝ)^t < (Q:ℝ)+1 := Nat.lt_floor_add_one _
  have b : (X:ℝ)^t≤2*Q := by linarith
  have pos : (0:ℝ)<X := by exact_mod_cast xp
  have qp : (0:ℝ)<Q := by linarith
  have le := log_le_log (rpow_pos_of_pos pos t) b
  rw [log_rpow pos,log_mul (by norm_num) qp.ne'] at le
  have lq := log_le_log (by norm_num : (0:ℝ)<2) q
  change log X≤(2/t)*log Q
  rw [div_mul_eq_mul_div,le_div_iff₀ tp]
  linarith

theorem subpower_recurrence_tests {α δ ε : ℝ} (ap : 0<α) (dp : 0<δ) (ep : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (A : ℕ) (S : Finset ℕ), S⊆range X →
      (∀ p∈(powerCutoff α X).primesLE, ∃ f : ℕ → ZMod p,
        (∀ n,f (n+2)=f n+f (n+1)) ∧ ∀ n∈S,∃ j,f j=(A+n:ℕ)) →
      (S.card:ℝ)≤ε*(X:ℝ)^δ := by
  let t := min α δ
  have tp : 0<t := lt_min ap dp
  have qt := power_cutoff_tends tp
  filter_upwards [eventually_ge_atTop 1,qt.eventually_ge_atTop 2,
    qt.eventually (small_in_polynomial_ranges (2/t) ep)] with X xp size uniform
  intro A S inside hits
  have one : (1:ℝ)≤X := by exact_mod_cast xp
  have small : powerCutoff t X≤powerCutoff α X :=
    Nat.floor_le_floor (rpow_le_rpow_of_exponent_le one (min_le_left ..))
  have cap (p : ℕ) (hp : p∈(powerCutoff t X).primesLE) : residueCount S p≤capacity p := by
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    obtain ⟨f,step,rows⟩ := hits p (Nat.mem_primesLE.mpr ⟨le.trans small,pr⟩)
    exact recurrent_residue_bound pr S A f step rows
  have hi := uniform X S inside (log_cutoff tp xp size) cap
  have limit : (powerCutoff t X:ℝ)≤(X:ℝ)^δ :=
    (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg X) t)).trans
      (rpow_le_rpow_of_exponent_le one (min_le_right ..))
  exact hi.trans (mul_le_mul_of_nonneg_left limit ep.le)

theorem subpower_prime_tests {α δ ε : ℝ} (ap : 0<α) (dp : 0<δ) (ep : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ A : ℕ, ((passing (powerCutoff α X) X A).card:ℝ)≤ε*(X:ℝ)^δ := by
  filter_upwards [subpower_recurrence_tests ap dp ep] with X uniform
  intro A
  apply uniform A _ (filter_subset _ _)
  intro p hp
  refine ⟨fun j => (lucasFibonacciSum j:ZMod p),?_,?_⟩
  · intro n
    simp only [lucas_fibonacci_sum_recurrence,Nat.cast_add]
    exact add_comm ..
  · intro n hn
    obtain ⟨j,hj⟩ := (mem_filter.mp hn).2 p hp
    exact ⟨j,(ZMod.natCast_eq_natCast_iff ..).mpr hj⟩

#print axioms subpower_recurrence_tests
#print axioms subpower_prime_tests
end
end Arxiv.«2211.10788».HosoyaLargerSieve
