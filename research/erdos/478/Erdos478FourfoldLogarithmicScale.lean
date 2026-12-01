import Erdos478ReflectedLinearCeiling
import Erdos478ReflectedCountCost

/-! Squaring the exponent in the smaller ceiling gives exactly the earlier
reflected-orbit ceiling. This doubles the double-logarithmic gain, uniformly
also at the successor cutoff used for abundance. -/
namespace Erdos478.TrimmedSchur
open ReflectedOrbit EffectiveResolvent Real Filter Finset

theorem index_lt_linear (n L : ℕ) : n < linearCeiling n L := by
  have b : n ≤ (2*n+4)^19 := (show n ≤ 2*n+4 by omega).trans (Nat.le_self_pow (by decide) _)
  have h := Nat.mul_le_mul (Nat.mul_le_mul b (orbitDegree_pos n)) (Nat.succ_pos L)
  simp only [Nat.mul_one] at h
  exact h.trans_lt Nat.lt_two_pow_self

theorem bracket (d N X : ℕ) (base : linearCeiling N (witnessBudget N d) ≤ X) :
    ∃ n≥N,linearCeiling n (witnessBudget n d) ≤ X ∧ X < linearCeiling (n+1) (witnessBudget (n+1) d) := by
  let P := fun k ↦ linearCeiling k (witnessBudget k d) ≤ X
  let n := Nat.findGreatest P X
  have lower := (index_lt_linear N _).le.trans base
  have good : P n := Nat.findGreatest_spec lower base
  exact ⟨n,Nat.le_findGreatest lower base,good,lt_of_not_ge
    (Nat.findGreatest_is_greatest (P:=P) (show n < n+1 by omega) ((index_lt_linear n _).trans_le good))⟩

open scoped Classical in
theorem count_at_cutoff {n d X : ℕ} (hn : 0 < n) (h : linearCeiling n (witnessBudget n d) ≤ X) :
    2^(witnessBudget n d) < ((range (X+1)).filter (CompleteEvenWitness n)).card := by
  apply (many_linear_witnesses n _ hn).trans_le
  exact card_le_card (filter_subset_filter _ (range_mono (Nat.add_le_add_right h 1)))

theorem log_square_cost {n L X : ℕ} (hX : 1 < X) (h : X ≤ linearCeiling n L) :
    4*log (log X) ≤ 2*log (log (orbitCeiling n L)) := by
  let z := linearScale n L
  have pos : 0 < z := by dsimp [z,linearScale];exact mul_pos (mul_pos (pow_pos (by omega) _) (orbitDegree_pos n)) (by omega)
  have realpos : 0 < (z:ℝ) := Nat.cast_pos.mpr pos
  have hl := log_le_log (by exact_mod_cast (Nat.zero_lt_of_lt hX) : 0 < (X:ℝ)) (Nat.cast_le.mpr h)
  have h1 : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
  have le := log_le_log h1 hl
  change log (log (X:ℝ)) ≤ log (log ((2^z:ℕ):ℝ)) at le
  rw [square_relation]
  change _ ≤ 2*log (log ((2^(z^2):ℕ):ℝ))
  push_cast at le ⊢
  rw [log_pow,log_mul realpos.ne' (by positivity)] at le
  rw [log_pow,log_mul (by positivity) (by positivity),Nat.cast_pow,log_pow]
  have ln : log (log 2) ≤ 0 := log_nonpos (by positivity) (by linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))])
  norm_num only [Nat.cast_ofNat] at ⊢
  linarith only [le,ln]

theorem four_count_cost (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,∀ X : ℕ,1 < X → X ≤ linearCeiling n (witnessBudget n d) →
      4*log (log X) ≤ (n:ℝ)*(n+1)*(log ((n:ℝ)*(n+1))+(2*log 2-3+4*log 2/d)+2*δ) := by
  filter_upwards [orbit_count_cost d hδ] with n old
  intro X hX h
  have le : linearCeiling n (witnessBudget n d) ≤ orbitCeiling n (witnessBudget n d) := by
    rw [square_relation]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide : 2≠0) _)
  exact (log_square_cost hX h).trans (old _ (hX.trans_le (h.trans le)) le_rfl)

theorem four_successor_cost (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,∀ X : ℕ,1 < X → X ≤ linearCeiling (n+1) (witnessBudget (n+1) d) →
      4*log (log X) ≤ (n:ℝ)*(n+1)*(log ((n:ℝ)*(n+1))+(2*log 2-3+4*log 2/d+3*δ)) := by
  filter_upwards [successor_count_cost d hδ] with n old
  intro X hX h
  have le : linearCeiling (n+1) (witnessBudget (n+1) d) ≤ orbitCeiling (n+1) (witnessBudget (n+1) d) := by
    rw [square_relation]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide : 2≠0) _)
  exact (log_square_cost hX h).trans (old _ (hX.trans_le (h.trans le)) le_rfl)

end Erdos478.TrimmedSchur

#print axioms Erdos478.TrimmedSchur.index_lt_linear
#print axioms Erdos478.TrimmedSchur.bracket
#print axioms Erdos478.TrimmedSchur.count_at_cutoff
#print axioms Erdos478.TrimmedSchur.log_square_cost
#print axioms Erdos478.TrimmedSchur.four_count_cost
#print axioms Erdos478.TrimmedSchur.four_successor_cost
