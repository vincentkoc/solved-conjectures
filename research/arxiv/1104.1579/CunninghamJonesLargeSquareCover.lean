import CunninghamJonesShiftedDivisorSums

/-! Large prime-square divisors are removed with a reciprocal-sum bound. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Nat Real
open scoped Classical
noncomputable section

def squareMultipleCover (Y X : ℕ) := ((Icc 1 X).filter (Y≤·)).biUnion fun q =>
  positiveMultiples X (q^2)

theorem large_square_count (Y X : ℕ) :
    (Y:ℝ)*(squareMultipleCover Y X).card≤(X:ℝ)*(1+Real.log X) := by
  let D := (Icc 1 X).filter (Y≤·)
  have cnt := card_biUnion_le (s:=D) (t:=fun q => positiveMultiples X (q^2))
  have b := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cnt : ((squareMultipleCover Y X).card:ℝ)≤_) (Nat.cast_nonneg (α:=ℝ) Y)
  push_cast at b
  rw [mul_sum] at b
  have term (q : ℕ) (hq : q∈D) : (Y:ℝ)*(positiveMultiples X (q^2)).card≤(X:ℝ)*(q:ℝ)⁻¹ := by
    have qp : 0<(q:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).1
    have dq : (Y:ℝ)≤q := by exact_mod_cast (mem_filter.mp hq).2
    have h := positive_multiples_bound (q^2) X
    push_cast at h
    rw [←div_eq_mul_inv,le_div_iff₀ qp]
    have pay := mul_le_mul_of_nonneg_right dq (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (positiveMultiples X (q^2)).card) qp.le)
    nlinarith only [pay,h]
  have sum := sum_le_sum (s:=D) term
  apply (b.trans sum).trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans (reciprocal_sum_bound X)

theorem outside_large_square {Y X j q : ℕ} (outside : j∉squareMultipleCover Y X)
    (jp : 0<j) (jx : j≤X) (qp : q.Prime) (qj : q∣j) (yq : Y≤q) : j.factorization q=1 := by
  have positive := qp.factorization_pos_of_dvd jp.ne' qj
  by_contra bad
  have le : 2≤j.factorization q := by omega
  have sq : q^2∣j := (qp.pow_dvd_iff_le_factorization jp.ne').mpr le
  apply outside
  refine mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨qp.pos,(Nat.le_of_dvd jp qj).trans jx⟩,yq⟩,?_⟩
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),jp.ne',sq⟩

#print axioms large_square_count
#print axioms outside_large_square
end
end CunninghamChain.JonesFactorCounting
