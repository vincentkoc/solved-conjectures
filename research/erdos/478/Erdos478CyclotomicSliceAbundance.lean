import Erdos478MovingModulusPrimeCeiling
import Erdos478FourfoldFactorialDeficit

/-! Translating avoidance to counts and to one simultaneous congruence. -/
namespace Erdos478.PeriodWitness
open Finset Real Filter EffectiveResolvent ReflectedOrbit TrimmedSchur
open scoped Classical

theorem count_up_to {s n d X : ℕ} (hs : s < n)
    (limit : linearCeiling n (witnessBudget n d)≤X) :
    2^(witnessBudget n d) < ((range (X+1)).filter (ProgressionWitness n s)).card :=
  (progression_count hs _).trans_le
    (card_le_card (filter_subset_filter _ (range_mono (Nat.add_le_add_right limit 1))))

theorem common_period {n s p : ℕ} (h : ProgressionWitness n s p) :
    (range s).lcm (fun i ↦ 2*(i+1)) ∣ p-1 := by
  apply Finset.lcm_dvd
  intro i hi
  exact h.2.1 _ (Nat.succ_pos _) (mem_range.mp hi)

theorem index_from_cost {n k : ℕ} {T : ℝ} (lt : 0 < log T)
    (cost : 4*T ≤ (n:ℝ)*(n+1)*log T) (window : (k:ℝ)^4 ≤ T/log T) :
    k ≤ Nat.sqrt n := by
  apply Nat.le_sqrt.mpr
  by_contra! bad
  have h : (n:ℝ)+1 ≤ (k:ℝ)^2 := by exact_mod_cast (show n+1≤k^2 by simpa [sq] using bad)
  have kpower : ((n:ℝ)+1)^2 ≤ (k:ℝ)^4 := by
    calc _ ≤ ((k:ℝ)^2)^2 := pow_le_pow_left₀ (by positivity) h 2
         _ = _ := by ring
  have strict : (n:ℝ)*(n+1)<4*(k:ℝ)^4 := by nlinarith [sq_nonneg (n:ℝ)]
  have final := mul_lt_mul_of_pos_right strict lt
  have bound := (le_div_iff₀ lt).mp window
  linarith only [cost,final,bound]

#print axioms count_up_to
#print axioms common_period
#print axioms index_from_cost
end Erdos478.PeriodWitness
