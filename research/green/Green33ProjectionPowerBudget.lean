import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-! Scalar estimates for the joint additive-basis and translate-cover budget. -/

namespace Green33Projection

private theorem root_bounds {b u m p : ℝ} (hu : 1 ≤ u)
    (large : (256*u)^6 < b) (me : (m+1)^2 ≤ 6*u*b) (projection : p^6 ≤ b^11) :
    192*u^2 < b ∧ 64*u*p < b^2 ∧ 64*u^2*(m+1) < b := by
  have up : 0 < u := by linarith
  have bp : 0 < b := lt_of_le_of_lt (by positivity) large
  have e2 : u^2 ≤ u^6 := pow_le_pow_right₀ hu (by decide)
  have e5 : u^5 ≤ u^6 := pow_le_pow_right₀ hu (by decide)
  have b2 : 192*u^2 < b := by
    rw [mul_pow] at large
    nlinarith only [large, e2, show 0 ≤ u^6 by positivity]
  have b5 : 24576*u^5 < b := by
    rw [mul_pow] at large
    nlinarith only [large, e5, show 0 ≤ u^6 by positivity]
  refine ⟨b2, ?_, ?_⟩
  · apply lt_of_pow_lt_pow_left₀ (n := 6) (sq_nonneg b)
    calc
      (64*u*p)^6 = (64*u)^6 * p^6 := mul_pow _ _ _
      _ ≤ (64*u)^6 * b^11 := by gcongr
      _ < b*b^11 := by
        apply mul_lt_mul_of_pos_right _ (pow_pos bp _)
        apply lt_of_le_of_lt _ large
        gcongr
        norm_num
      _ = (b^2)^6 := by ring
  · apply lt_of_pow_lt_pow_left₀ (n := 2) bp.le
    calc
      (64*u^2*(m+1))^2 = 4096*u^4*(m+1)^2 := by ring
      _ ≤ 4096*u^4*(6*u*b) := by gcongr
      _ = (24576*u^5)*b := by ring
      _ < b*b := mul_lt_mul_of_pos_right b5 bp
      _ = b^2 := by ring

/-- A bound on both normalized excesses bounds the basis size by a sixth
power. The parameter k bounds the number of preimages under doubling. -/
theorem profile_power_budget {b c n e r m p k h : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 1 ≤ r) (hm : 0 ≤ m)
    (hp : 0 ≤ p) (hk : 0 ≤ k) (hh : 0 ≤ h) (mc : m ≤ c)
    (count : b*c = n+e) (order : 2*n ≤ b^2+2)
    (basisCost : b^2 ≤ 2*n+h*b) (mixCost : e ≤ h*b)
    (energy : (b-1)*(b-2) ≤ (r-1)*(b^2+b-2*n))
    (overlap : m^2 ≤ m+2*e) (proj : p^6 ≤ c^8*b^3)
    (row : c*(2*c+r) ≤ b*c + (m+1)*e + k*p + 2*c) :
    b ≤ (256*(k+1)*(h+1))^6 := by
  by_contra! big
  let t := h+1
  let u := (k+1)*t
  have ht : 1 ≤ t := by dsimp [t]; linarith
  have htu : t ≤ u := by dsimp only [u]; nlinarith [mul_nonneg hk (zero_le_one.trans ht)]
  have hu := ht.trans htu
  have hu0 : 0 ≤ u := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hkt : k*t ≤ u := by dsimp only [u]; nlinarith
  have large : (256*u)^6 < b := by simpa only [u,t,mul_assoc] using big
  have u2 : u ≤ u^2 := by nlinarith only [mul_nonneg hu0 (sub_nonneg.mpr hu)]
  have u6 : u^2 ≤ u^6 := pow_le_pow_right₀ hu (by decide)
  have huge : 192*u^2 < b := by rw [mul_pow] at large; nlinarith only [large,u6,pow_nonneg hu0 6]
  have bp : 0 < b := by linarith
  have four : 4 ≤ b := by linarith
  have bh : 2*h+2 ≤ b := by dsimp [t] at ht htu; linarith
  have cb : c ≤ b := by
    apply le_of_mul_le_mul_left (a := 2*b) _ (by positivity)
    nlinarith only [count,order,mixCost,mul_nonneg hb (sub_nonneg.mpr bh),four]
  have b2c : b ≤ 2*c+h := by
    apply le_of_mul_le_mul_left (a := b) _ bp
    nlinarith only [basisCost,count,he]
  have b4c : b ≤ 4*c := by linarith
  have rb : b ≤ 4*t*r := by
    have one : b^2+b-2*n ≤ t*b := by dsimp [t]; nlinarith only [basisCost]
    have cap := mul_le_mul_of_nonneg_left one (sub_nonneg.mpr hr)
    apply le_of_mul_le_mul_right (a := b) _ bp
    nlinarith only [energy,cap,mul_nonneg ht0 hb,
      mul_nonneg (by linarith : 0 ≤ b-4) (by linarith : 0 ≤ b-2),four]
  have proj' : p^6 ≤ b^11 := by
    calc
      _ ≤ _ := proj
      _ ≤ b^8*b^3 := by gcongr
      _ = _ := by ring
  have msmall : (m+1)^2 ≤ 6*u*b := by
    have hu1 := mul_le_mul_of_nonneg_right hu hb
    have hcost : h*b ≤ u*b := mul_le_mul_of_nonneg_right (by dsimp [t] at htu; linarith) hb
    nlinarith only [overlap, mixCost, mc, cb, hu1, hcost, four]
  obtain ⟨base,projected,translated⟩ := root_bounds hu large msmall proj'
  have lhs : b^2 ≤ 16*t*(c*r) := by
    have z := mul_le_mul_of_nonneg_right rb hb
    have w := mul_le_mul_of_nonneg_left b4c (mul_nonneg ht0 (by linarith : 0 ≤ r))
    nlinarith only [z,w]
  have rows : c*r ≤ c*(h+2)+(m+1)*e+k*p := by
    nlinarith only [row,mul_le_mul_of_nonneg_left b2c hc]
  have h1 : 16*t*(c*(h+2)) ≤ 48*u^2*b := by
    have hplus : h+2 ≤ 3*u := by dsimp [t] at htu; linarith
    calc
      _ ≤ 16*u*(b*(3*u)) := by gcongr
      _ = _ := by ring
  have h2 : 16*t*(k*p) ≤ 16*u*p := by
    nlinarith only [mul_le_mul_of_nonneg_right hkt hp]
  have h3 : 16*t*((m+1)*e) ≤ 16*u^2*(m+1)*b := by
    have eub : e ≤ u*b := mixCost.trans (mul_le_mul_of_nonneg_right
      (by dsimp [t] at htu; linarith) hb)
    calc
      _ ≤ 16*u*((m+1)*(u*b)) := by gcongr
      _ = _ := by ring
  nlinarith only [lhs,mul_le_mul_of_nonneg_left rows (by positivity : 0 ≤ 16*t),
    h1,h2,h3,mul_lt_mul_of_pos_right base bp,projected,mul_lt_mul_of_pos_right translated bp]

#print axioms profile_power_budget

end Green33Projection
