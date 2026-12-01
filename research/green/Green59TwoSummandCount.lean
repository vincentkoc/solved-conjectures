import FormalConjectures.GreensOpenProblems.«59»
import GrimmSmoothRankin

/-! Rankin's bound for the number of targets with two positive smooth summands. -/
namespace Green59TwoSummandCount
open Finset Real

noncomputable def targets (N : ℕ) (Y : ℝ) : Finset ℕ := by
  classical
  exact (Icc 2 N).filter fun n => ∃ a b : ℕ, 0<a ∧ 0<b ∧ a+b=n ∧ Green59.IsSmooth Y a ∧ Green59.IsSmooth Y b

theorem smooth_iff {Y : ℝ} (yp : 0 ≤ Y) {m : ℕ} (mp : 0 < m) :
    Green59.IsSmooth Y m ↔ m ∈ (⌊Y⌋₊+1).smoothNumbers := by
  constructor
  · intro h
    refine ⟨mp.ne',fun p hp => Nat.lt_succ_of_le (Nat.le_floor ?_)⟩
    exact h p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)
  · intro h p hp
    have l := h.2 p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
    exact (by exact_mod_cast Nat.le_of_lt_succ l : (p:ℝ) ≤ ⌊Y⌋₊).trans (Nat.floor_le yp)

theorem ordered_pairs {Y : ℝ} (yp : 0 ≤ Y) (N : ℕ) :
    (targets N Y).card ≤ (Nat.smoothNumbersUpTo N (⌊Y⌋₊+1)).card^2 := by
  classical
  let S := Nat.smoothNumbersUpTo N (⌊Y⌋₊+1)
  have sub : targets N Y ⊆ (S ×ˢ S).image (fun z => z.1+z.2) := by
    intro n hn
    obtain ⟨hm,a,b,ap,bp,eqn,ha,hb⟩ := mem_filter.mp hn
    have upper := (mem_Icc.mp hm).2
    apply mem_image.mpr
    refine ⟨(a,b),mem_product.mpr ⟨?_,?_⟩,eqn⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),(smooth_iff yp ap).mp ha⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),(smooth_iff yp bp).mp hb⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (by simp [S,pow_two]))

theorem rankin {Y s : ℝ} (yp : 0 ≤ Y) (sp : 0 < s) {N : ℕ} (np : 0 < N) :
    ((targets N Y).card:ℝ) ≤ exp (2*(s*log N +
      ∑ p ∈ ⌊Y⌋₊.primesLE, -log (1-(p:ℝ)^(-s)))) := by
  let S := Nat.smoothNumbersUpTo N (⌊Y⌋₊+1)
  have pair : ((targets N Y).card:ℝ) ≤ (S.card:ℝ)^2 := by exact_mod_cast ordered_pairs yp N
  have bd := Grimm.SmoothIntervals.rankin N (⌊Y⌋₊+1) sp
  have prod : exp (∑ p ∈ ⌊Y⌋₊.primesLE, -log (1-(p:ℝ)^(-s))) =
      ∏ p ∈ ⌊Y⌋₊.primesLE, (1-(p:ℝ)^(-s))⁻¹ := by
    rw [Real.exp_sum]
    apply prod_congr rfl
    intro p hp
    rw [Real.exp_neg,Real.exp_log]
    exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt) (by linarith))
  change (S.card:ℝ) ≤ (N:ℝ)^s * ∏ p ∈ ⌊Y⌋₊.primesLE, (1-(p:ℝ)^(-s))⁻¹ at bd
  rw [← prod,rpow_def_of_pos (by exact_mod_cast np : 0 < (N:ℝ)),← exp_add] at bd
  apply pair.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) bd 2).trans_eq ?_)
  rw [← exp_nat_mul]
  congr 1
  ring

#print axioms Green59TwoSummandCount.targets
#print axioms Green59TwoSummandCount.smooth_iff
#print axioms Green59TwoSummandCount.ordered_pairs
#print axioms Green59TwoSummandCount.rankin
end Green59TwoSummandCount
