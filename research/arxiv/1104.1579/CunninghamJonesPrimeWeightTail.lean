import CunninghamJonesRegularBaseRows
import Erdos478IntegralMeanCalibration

/-! Converting prime-factor bit weights into a bound relative to the prime count. -/
namespace CunninghamChain.JonesOrderGrid
open Finset Real Filter
open scoped Classical Topology
noncomputable section

private theorem weight_power (X : ℕ) (s : Finset ℕ) :
    X^(s.filter fun q => X.sqrt < q).card ≤ 2^(2*primeWeight s) := by
  let hi := s.filter fun q => X.sqrt < q
  have wt := weight_mono (show hi ⊆ s from filter_subset ..)
  calc
    X^hi.card = ∏ _q∈hi,X := by simp
    _ ≤ ∏ q∈hi,q^2 := prod_le_prod' fun _ h => (Nat.sqrt_lt'.mp (mem_filter.mp h).2).le
    _ ≤ ∏ q∈hi,2^(2*(Nat.log 2 q+1)) := by
      apply prod_le_prod'
      intro q _
      have h : q ≤ 2^(Nat.log 2 q+1) := (Nat.lt_pow_of_log_lt (by decide : 1<2) (Nat.lt_succ_self _)).le
      rw [Nat.mul_comm 2,pow_mul]
      exact Nat.pow_le_pow_left h 2
    _ = 2^(2*primeWeight hi) := by rw [prod_pow_eq_pow_sum,primeWeight,mul_sum]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 wt)

theorem weight_counting : ∀ᶠ X : ℕ in atTop, ∀ s : Finset ℕ,
    (s.card:ℝ)/X.primeCounting ≤ (sqrt X+1)/X.primeCounting+4*(primeWeight s:ℝ)/X := by
  filter_upwards [Erdos478.MaximalWindows.chebyshev_denominator,eventually_ge_atTop 2] with X den hx
  intro s
  have xp : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
  have xl : (1:ℝ)<X := by exact_mod_cast (by omega : 1<X)
  have c : 0 < log 2/2 := by positivity
  have pp := pos_of_mul_pos_left ((mul_pos c xp).trans_le den) (log_pos xl).le
  let hi := s.filter fun q => X.sqrt < q
  have sub : s ⊆ range (X.sqrt+1) ∪ hi := by
    intro q hq
    by_cases h : X.sqrt < q
    · exact mem_union_right _ (mem_filter.mpr ⟨hq,h⟩)
    · exact mem_union_left _ (mem_range.mpr (by omega))
  have cnt := (card_le_card sub).trans (card_union_le ..)
  rw [card_range] at cnt
  have cc : (s.card:ℝ) ≤ sqrt X+1+(hi.card:ℝ) := by
    have r : (s.card:ℝ) ≤ (X.sqrt:ℝ)+1+(hi.card:ℝ) := by exact_mod_cast cnt
    linarith only [r,Real.nat_sqrt_le_real_sqrt (a:=X)]
  have raw : (X:ℝ)^hi.card ≤ (2:ℝ)^(2*primeWeight s) := by exact_mod_cast weight_power X s
  have weight := log_le_log (pow_pos xp _) raw
  rw [log_pow,log_pow] at weight
  push_cast at weight
  have bound : (hi.card:ℝ)/X.primeCounting ≤ 4*(primeWeight s:ℝ)/X := by
    rw [div_le_div_iff₀ pp xp]
    apply (mul_le_mul_iff_right₀ c).mp
    nlinarith only [mul_le_mul_of_nonneg_left den (Nat.cast_nonneg hi.card),
      mul_le_mul_of_nonneg_right weight (Nat.cast_nonneg X.primeCounting)]
  have all := div_le_div_of_nonneg_right cc pp.le
  rw [add_div] at all
  linarith only [all,bound]

#print axioms weight_counting
end
end CunninghamChain.JonesOrderGrid
