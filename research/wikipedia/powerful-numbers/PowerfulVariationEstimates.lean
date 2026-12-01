import PowerfulFloorVariation

/-! Finite error estimates on the scale x = y¹⁸. -/

set_option pp.fullNames true
open Real

namespace PowerfulNumbersDensity.SquarefreeLaw

theorem deficit_error {A B C y R : ℝ} (hA : 0 < A) (hy : 0 < y)
    (h : |R - A*y^9 - B*y^6| ≤ C*y^3) :
    |(1 - R/(A*y^9)) + B/(A*y^3)| ≤ C/(A*y^6) := by
  have he : (1 - R/(A*y^9)) + B/(A*y^3) = -(R-A*y^9-B*y^6)/(A*y^9) := by
    field_simp
    ring
  rw [he, abs_div, abs_neg, abs_of_pos (by positivity : 0<A*y^9)]
  calc
    _ ≤ (C*y^3)/(A*y^9) := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by field_simp

theorem deficit_upper {A B C y q : ℝ} (hA : 0<A) (hy : 1≤y) (hC : 0≤C)
    (he : |(1-q) + B/(A*y^3)| ≤ C/(A*y^6)) :
    1-q ≤ ((|B|+C)/A)/y^3 := by
  have hy0 : 0<y := by linarith
  have hmono : A*y^3 ≤ A*y^6 := by gcongr <;> norm_num
  have hc' := div_le_div_of_nonneg_left hC (by positivity : 0 < A*y^3) hmono
  have hb := div_le_div_of_nonneg_right (neg_le_abs B) (by positivity : 0≤A*y^3)
  have hf : ((|B|+C)/A)/y^3 = |B|/(A*y^3)+C/(A*y^3) := by field_simp
  rw [hf]
  rw [neg_div] at hb
  linarith [(abs_le.mp he).2]

theorem window_cost {A y D q tail k : ℝ} (hA : 0<A) (hy : 0<y) (hD : 0≤D)
    (hq : 1/2 ≤ q) (ht0 : 0≤tail) (ht : tail ≤ 2/(A*y^2))
    (hd : 1-q ≤ D/y^3) (hk : k ≤ 3*y^4) :
    (1-q)*tail/q + k/(A*y^9) ≤ (4*D/A+3/A)/y^5 := by
  have hq0 : (0:ℝ)<1/2 := by norm_num
  have hprod := mul_le_mul hd ht ht0 (div_nonneg hD (by positivity))
  calc
    _ ≤ (D/y^3)*(2/(A*y^2))/(1/2) + (3*y^4)/(A*y^9) := add_le_add
      (div_le_div₀ (by positivity) hprod hq0 hq)
      (div_le_div_of_nonneg_right hk (by positivity))
    _ = _ := by field_simp; ring

theorem variation_error {A B C y q d cost D : ℝ} (hA : 0<A) (hy : 1≤y) (hC : 0≤C)
    (he : |(1-q)+B/(A*y^3)| ≤ C/(A*y^6)) (hd₁ : 1-q-cost ≤ d) (hd₂ : d ≤ 1-q)
    (hc : cost ≤ (4*D/A+3/A)/y^5) (hD : 0≤D) :
    |d+B/(A*y^3)| ≤ ((4*D/A+3/A)+C/A)/y^5 := by
  have hy0 : 0<y := by linarith
  have hmono : A*y^5 ≤ A*y^6 := by gcongr <;> norm_num
  have hsmall := div_le_div_of_nonneg_left hC (by positivity : 0 < A*y^5) hmono
  have hf : ((4*D/A+3/A)+C/A)/y^5 = (4*D/A+3/A)/y^5 + C/(A*y^5) := by
    field_simp
  have hpos : 0≤(4*D/A+3/A)/y^5 := by positivity
  rw [hf, abs_le]
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]

#print axioms PowerfulNumbersDensity.SquarefreeLaw.deficit_error
#print axioms PowerfulNumbersDensity.SquarefreeLaw.variation_error

end PowerfulNumbersDensity.SquarefreeLaw
