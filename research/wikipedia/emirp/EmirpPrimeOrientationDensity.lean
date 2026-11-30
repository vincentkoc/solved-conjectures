import EmirpOrientationOscillation

/-! The ordinary fraction of primes, and comparison of inclusive and exclusive cutoffs. -/
namespace Emirp.Orientation

open Finset Filter Real
open scoped Topology

theorem inclusive_to_exclusive {P : ℕ → Prop} {c : ℝ}
    (h : Tendsto (fun N : ℕ => (count P (N+1):ℝ)*log N/N) atTop (𝓝 c)) :
    asymptotic P c := by
  have small : Tendsto (fun N : ℕ => log (N:ℝ)/N) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have gap : ∀ N : ℕ, count P N ≤ count P (N+1) ∧ count P (N+1) ≤ count P N+1 := by
    intro N
    have le : block P N (N+1) ≤ 1 := by
      classical
      simpa [block] using (card_filter_le (Ico N (N+1)) (fun n : ℕ => n.Prime ∧ P n))
    have eq := count_block P (A:=N) (B:=N+1) (Nat.le_succ N)
    omega
  have g (N : ℕ) : (count P (N+1):ℝ)*log N/N-log N/N ≤ (count P N:ℝ)*log N/N ∧
      (count P N:ℝ)*log N/N ≤ (count P (N+1):ℝ)*log N/N := by
    have lo : (count P N : ℝ) ≤ count P (N+1) := by exact_mod_cast (gap N).1
    have hi : (count P (N+1):ℝ) ≤ count P N+1 := by exact_mod_cast (gap N).2
    have nonneg : 0 ≤ log (N:ℝ)/N := by positivity
    constructor
    · calc
        _ = ((count P (N+1):ℝ)-1)*(log N/N) := by ring
        _ ≤ (count P N:ℝ)*(log N/N) := mul_le_mul_of_nonneg_right (by linarith) nonneg
        _ = _ := by ring
    · simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right lo nonneg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using h.sub small) h
    (fun N => (g N).1) (fun N => (g N).2)

theorem relative_orientation_no_limit (ap : ProgressionCounts) (c : ℝ) :
    ¬ Tendsto (fun N : ℕ => (count (fun p => reverse10 p<p) N:ℝ)/N.primeCounting') atTop (𝓝 c) := by
  intro hyp
  have allP : Tendsto (fun N : ℕ => (N.primeCounting':ℝ)*log N/N) atTop (𝓝 1) := by
    have h := ap 1 0 (by decide) (by decide) (by decide)
    simpa [asymptotic,count,Nat.mod_one,← Nat.primesBelow_card_eq_primeCounting',Nat.primesBelow] using h
  apply orientation_not_asymptotic ap c
  have res := hyp.mul allP
  rw [mul_one] at res
  apply res.congr'
  filter_upwards [Nat.tendsto_primeCounting'.eventually_gt_atTop 0] with N pos
  have nz : (N.primeCounting':ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  change (count smaller N:ℝ)/N.primeCounting'*((N.primeCounting':ℝ)*log N/N)=_
  field_simp

#print axioms Emirp.Orientation.inclusive_to_exclusive
#print axioms Emirp.Orientation.relative_orientation_no_limit

end Emirp.Orientation
