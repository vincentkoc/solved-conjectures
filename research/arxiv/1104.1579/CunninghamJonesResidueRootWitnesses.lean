import CunninghamJonesDyadicConjugacy

/-! Lifting binary roots by a resultant and separating lifts by Bézout and conjugacy. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial

theorem small_value_of_even_resultant {j : ℕ} (hj : 0<j) (W : ℤ[X])
    (even : (2:ℤ)∣(limitForm j).resultant W (j+1) W.natDegree) :
    ∃ z∈(model j).roots, ‖atRoot z W‖<1 := by
  by_contra! all
  have h := resultant_lower (e:=0) hj W le_rfl (by simpa [radius] using all)
  exact h (by simpa using even)

theorem disjoint_small_values {A B : ℤ[X]} (cop : IsCoprime (A.map (reduction 1)) (B.map (reduction 1)))
    {z : Dyadic} (zp : ‖z‖≤1) (a : ‖atRoot z A‖<1) (b : ‖atRoot z B‖<1) : False := by
  obtain ⟨u,v,bez⟩ := cop
  have surj := Polynomial.map_surjective (f:=reduction 1) (ZMod.ringHom_surjective _)
  obtain ⟨U,rfl⟩ := surj u
  obtain ⟨V,rfl⟩ := surj v
  let W := U*A+V*B
  have same : W.map (reduction 1)=(1:ℤ[X]).map (reduction 1) := by simpa [W] using bez
  have delta := congruent_eval same zp
  have small (F G : ℤ[X]) (h : ‖atRoot z G‖<1) : ‖atRoot z (F*G)‖<1 := by
    rw [map_mul,norm_mul]
    simpa using mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (integral_eval zp F) h (norm_nonneg _) zero_lt_one
  have w : ‖atRoot z W‖<1 := by
    dsimp only [W];rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (small U A a) (small V B b))
  have diff : ‖atRoot z W-1‖<1 := by
    simp only [map_sub,map_one] at delta
    exact delta.trans_lt (by norm_num [radius])
  have le := (IsUltrametricDist.norm_add_le_max (atRoot z W) (-(atRoot z W-1))).trans_lt
    (max_lt w (by rwa [norm_neg]))
  simp at le

theorem distinct_residue_minpolys {A B : ℤ[X]} (cop : IsCoprime (A.map (reduction 1)) (B.map (reduction 1)))
    {x y : Dyadic} (xp : ‖x‖≤1) (a : ‖atRoot x A‖<1) (b : ‖atRoot y B‖<1) :
    localPoly x≠localPoly y := by
  intro eq
  exact disjoint_small_values cop xp a ((conjugate_norm eq B).trans_lt b)

#print axioms small_value_of_even_resultant
#print axioms disjoint_small_values
#print axioms distinct_residue_minpolys
end CunninghamChain.JonesFactorCounting
