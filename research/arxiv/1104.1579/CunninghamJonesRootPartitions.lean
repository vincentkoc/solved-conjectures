import CunninghamJonesDyadicEvaluations
import CunninghamJonesSmallFactorData

/-! A binary partition of the fixed dyadic roots detects incompatible factors. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial

theorem evaluation_separation {t j e : ℕ} (hj : 0<j) (ot : Odd t) (large : 2*e≤t)
    (good : ¬(2:ℤ)^e∣limitDiscriminant j) (p : FactorPair t j) {z : Dyadic}
    (root : atRoot z (limitForm j)=0) :
    (radius e < ‖atRoot z p.left‖ ↔ ‖atRoot z p.right‖≤radius e) := by
  have small := small_root hj root
  have cross := factor_precision ot (by omega) p.left_monic p.right_monic p.left_degree
    p.right_degree p.product_eq p.total_degree good
  have rlarge : radius e < ‖((p.left.resultant p.right : ℤ):Dyadic)‖ := lt_of_not_ge (norm_dvd.not.mpr cross)
  obtain ⟨U,V,_,_,bez⟩ := exists_mul_add_mul_eq_C_resultant p.left p.right le_rfl le_rfl
    (Or.inl p.left_degree.ne')
  have be := congrArg (atRoot z) bez
  rw [map_add,map_mul,map_mul] at be
  have valC (k : ℤ) : atRoot z (C k)=(k:Dyadic) := eval₂_C ..
  rw [valC] at be
  have sup := IsUltrametricDist.norm_add_le_max (atRoot z p.left*atRoot z U) (atRoot z p.right*atRoot z V)
  rw [be,norm_mul,norm_mul] at sup
  have bound := le_trans sup (max_le_max
    (mul_le_of_le_one_right (norm_nonneg _) (integral_eval small U))
    (mul_le_of_le_one_right (norm_nonneg _) (integral_eval small V)))
  have sep := rlarge.trans_le bound
  have eq : (C (3:ℤ)*(p.left*p.right)).map (reduction (2*e))=(limitForm j).map (reduction (2*e)) := by
    rw [Polynomial.map_mul,Polynomial.map_C,p.product_eq]
    simpa only [reduction,map_ofNat] using scaled_form (j:=j) (s:=2*e) ot large
  have clos := congruent_eval eq small
  rw [map_sub,root,sub_zero,map_mul,valC,map_mul,norm_mul,norm_mul] at clos
  norm_num only [Int.cast_ofNat] at clos
  rw [norm_three,one_mul] at clos
  have rad : radius (2*e)=(radius e)^2 := by unfold radius;rw [← pow_mul,Nat.mul_comm]
  rw [rad,sq] at clos
  have pos : 0<radius e := by unfold radius;positivity
  constructor
  · intro big
    by_contra! high
    exact (not_lt_of_ge clos) (mul_lt_mul_of_le_of_lt_of_pos_of_nonneg big.le high pos (norm_nonneg _))
  · intro low
    rcases lt_max_iff.mp sep with left|right
    · exact left
    · exact (not_lt_of_ge low right).elim

theorem mixed_sum_large {t u j e : ℕ} (hj : 0<j) (ou : Odd u) (large : 2*e≤u)
    (good : ¬(2:ℤ)^e∣limitDiscriminant j) (p : FactorPair t j) (q : FactorPair u j) {z : Dyadic}
    (root : atRoot z (limitForm j)=0)
    (agree : radius e<‖atRoot z p.left‖ ↔ radius e<‖atRoot z q.left‖) :
    radius e<‖atRoot z (p.left+q.right)‖ := by
  have pair := evaluation_separation hj ou large good q root
  rw [map_add]
  by_cases h : radius e<‖atRoot z p.left‖
  · have lo := pair.mp (agree.mp h)
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt (lo.trans_lt h))]
    exact h.trans_le (le_max_left ..)
  · have lo := le_of_not_gt h
    have hi : radius e<‖atRoot z q.right‖ := lt_of_not_ge fun r => h (agree.mpr (pair.mpr r))
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt (lo.trans_lt hi))]
    exact hi.trans_le (le_max_right ..)

#print axioms evaluation_separation
#print axioms mixed_sum_large
end CunninghamChain.JonesFactorCounting
