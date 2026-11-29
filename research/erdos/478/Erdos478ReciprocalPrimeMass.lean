import Erdos478AbelWeightComparison
import Erdos478ProportionalPrimeLengths

/-! # Reciprocal sums of selected primes from a selected prime number theorem -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real BandWeights
open scoped Classical
noncomputable section

def harmonicMass (P : ℕ → Prop) (J : ℕ) : ℝ := ∑ k∈lengths P 3 J, (k:ℝ)⁻¹

def logEntry (P : ℕ → Prop) (i : ℕ) : ℝ :=
  if P (i+4) ∧ (i+4).Prime then log (i+4 : ℕ) else 0

theorem logEntry_sum (P : ℕ → Prop) (n : ℕ) :
    (∑ i∈range n, logEntry P i)=primeWeight P (n+3)-primeWeight P 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold primeWeight logEntry
    rw [show n+1+3=n+3+1 by omega,Finset.sum_Ioc_succ_top (Nat.zero_le (n+3))]
    ring

theorem reciprocal_sum (P : ℕ → Prop) (n : ℕ) :
    (∑ i∈range n, logEntry P i*logWeight (4+i))=harmonicMass P (n+3) := by
  induction n with
  | zero => simp [harmonicMass,lengths]
  | succ n ih =>
    rw [sum_range_succ,ih]
    simp only [harmonicMass,lengths,sum_filter]
    rw [show n+1+3=n+3+1 by omega,Finset.sum_Ioc_succ_top (show 3≤n+3 by omega)]
    congr 1
    have eq : ((n+4:ℕ):ℝ)=4+n := by push_cast; ring
    have ln : log (4+(n:ℝ))≠0 := (log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) n])).ne'
    by_cases h : P (n+4) ∧ (n+4).Prime <;> simp [logEntry,h,logWeight,eq]
    field_simp

theorem logEntry_limit {P : ℕ → Prop} {c : ℝ} (input : countingInput P c) :
    Tendsto (fun n : ℕ => (∑ i∈range n, logEntry P i)/(n:ℝ)) atTop (𝓝 c) := by
  have w := (prime_weight_limit input).comp (tendsto_add_atTop_nat 3)
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have shift := (tendsto_const_nhds (x:=(1:ℝ))).add (hn.const_div_atTop 3)
  rw [add_zero] at shift
  have lim := (w.mul shift).sub (hn.const_div_atTop (primeWeight P 3))
  rw [mul_one,sub_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with n h
  rw [logEntry_sum]
  change primeWeight P (n+3)/((n+3:ℕ):ℝ)*(1+3/(n:ℝ))-primeWeight P 3/n=_
  push_cast
  have pos : 0<(n:ℝ) := by exact_mod_cast h
  field_simp

private theorem shifted_anti : Antitone (fun n : ℕ => logWeight (4+n)) :=
  fun a b h => logWeight_anti (by change 2≤4+(a:ℝ); linarith [Nat.cast_nonneg (α:=ℝ) a])
    (by change 2≤4+(b:ℝ); linarith [Nat.cast_nonneg (α:=ℝ) b]) (by exact_mod_cast (Nat.add_le_add_left h 4))

private theorem shifted_nonnegative (n : ℕ) : 0≤logWeight (4+n) :=
  inv_nonneg.mpr (mul_nonneg (by positivity) (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])))

/-- The bounds are additive constants for every truncation, for every pair of
coefficients strictly below and above the prime density. -/
theorem harmonic_sandwich {P : ℕ → Prop} {c d e : ℝ} (input : countingInput P c)
    (hd : 0≤d) (dc : d<c) (ce : c<e) :
    ∃ A B : ℝ, ∀ J : ℕ, 3≤J → d*log (log J)-A≤harmonicMass P J ∧ harmonicMass P J≤e*log (log J)+B := by
  have lim := logEntry_limit input
  have lower : ∀ᶠ n in atTop, (∑ _i∈range n, d)≤∑ i∈range n, logEntry P i := by
    filter_upwards [lim.eventually_const_lt dc,eventually_gt_atTop 0] with n h pos
    have k : 0<(n:ℝ) := by exact_mod_cast pos
    simpa [mul_comm] using ((lt_div_iff₀ k).mp h).le
  have upper : ∀ᶠ n in atTop, (∑ i∈range n, logEntry P i)≤∑ _i∈range n, e := by
    filter_upwards [lim.eventually_lt_const ce,eventually_gt_atTop 0] with n h pos
    have k : 0<(n:ℝ) := by exact_mod_cast pos
    simpa [mul_comm] using ((div_lt_iff₀ k).mp h).le
  obtain ⟨A,lo⟩ := weighted_prefix shifted_anti shifted_nonnegative lower
  obtain ⟨B,hi⟩ := weighted_prefix shifted_anti shifted_nonnegative upper
  refine ⟨A+d*log (log 4),B-e*log (log 3),?_⟩
  intro J hJ
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hJ
  obtain ⟨L,U⟩ := shifted_weight_bounds n
  have down := lo n
  have up := hi n
  rw [← mul_sum,reciprocal_sum] at down
  rw [← mul_sum,reciprocal_sum] at up
  have small : log (log (3+n))≤log (log (4+n)) := by
    have t : 1<(3:ℝ)+n := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact log_le_log (log_pos t) (log_le_log (by linarith) (by linarith))
  rw [Nat.add_comm 3 n]
  push_cast
  rw [add_comm (n:ℝ) 3]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right small (log (log 4)) |>.trans L) hd,down]
  · linarith only [mul_le_mul_of_nonneg_left U (hd.trans (dc.trans ce).le),up]

#print axioms logEntry_sum
#print axioms reciprocal_sum
#print axioms logEntry_limit
#print axioms harmonic_sandwich
end
end Erdos478.CollisionPatterns
