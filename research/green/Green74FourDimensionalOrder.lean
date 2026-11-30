import Green74QuinticAffineGrid
import Green74CoordinatePlaneSlices
import Mathlib.NumberTheory.Bertrand

/-! The fixed-dimension-four order in Green's problem 74. -/

namespace Green74FourDimensionalOrder

open Filter Asymptotics Finset

/-- An odd prime grid embeds in every larger one-based box. -/
theorem prime_lower {p N : ℕ} [Fact p.Prime] (hp : 2 < p) (hN : p ≤ N) :
    (p-1)^2 ≤ Green74.maxNoFiveCoplanar 4 N := by
  obtain ⟨A,grid,size,cap⟩ := Green74QuinticAffineGrid.prime_grid p hp
  apply size.trans
  apply le_csSup
  · refine ⟨N^4,?_⟩
    rintro m ⟨B,sub,rfl,_⟩
    exact (card_le_card sub).trans (by simp)
  · refine ⟨A,?_,rfl,cap⟩
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro j
    obtain ⟨lo,hi⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp (grid hx) j)
    exact mem_Icc.mpr ⟨lo,hi.trans hN⟩

/-- Bertrand's postulate interpolates the prime construction to all boxes. -/
theorem bounds {N : ℕ} (hN : 4 ≤ N) :
    (N/2)^2 ≤ Green74.maxNoFiveCoplanar 4 N ∧
      Green74.maxNoFiveCoplanar 4 N ≤ 4*N^2 := by
  obtain ⟨p,hp,gt,le⟩ := Nat.exists_prime_lt_and_le_two_mul (N/2) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨(Nat.pow_le_pow_left (by omega : N/2 ≤ p-1) 2).trans (prime_lower (by omega) (by omega)),
    Green74CoordinatePlaneSlices.upper N⟩

/-- The answer to the fixed-dimension order question for `d=4`. -/
theorem order : (fun N : ℕ => (Green74.maxNoFiveCoplanar 4 N : ℝ)) =Θ[atTop]
    (fun N => (N:ℝ)^2) := by
  constructor
  · refine isBigO_iff.mpr ⟨4,?_⟩
    filter_upwards with N
    have h := Green74CoordinatePlaneSlices.upper N
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Green74.maxNoFiveCoplanar 4 N)),
      abs_of_nonneg (sq_nonneg (N:ℝ))] using (show (Green74.maxNoFiveCoplanar 4 N:ℝ) ≤ 4*(N:ℝ)^2 by
        exact_mod_cast h)
  · refine isBigO_iff.mpr ⟨9,?_⟩
    filter_upwards [eventually_ge_atTop 4] with N hN
    have h := (bounds hN).1
    have n : N ≤ 3*(N/2) := by omega
    have bound : N^2 ≤ 9*Green74.maxNoFiveCoplanar 4 N := by
      calc
        _ ≤ (3*(N/2))^2 := Nat.pow_le_pow_left n 2
        _ = 9*(N/2)^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Green74.maxNoFiveCoplanar 4 N)),
      abs_of_nonneg (sq_nonneg (N:ℝ))] using (show (N:ℝ)^2 ≤ 9*(Green74.maxNoFiveCoplanar 4 N:ℝ) by
        exact_mod_cast bound)

end Green74FourDimensionalOrder

#print axioms Green74FourDimensionalOrder.prime_lower
#print axioms Green74FourDimensionalOrder.bounds
#print axioms Green74FourDimensionalOrder.order
