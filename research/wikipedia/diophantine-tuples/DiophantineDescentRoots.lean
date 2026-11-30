import FormalConjectures.Wikipedia.DiophantineTuple

/-! # Reversing regular extension at a fixed Diophantine pair -/

namespace DiophantineTuple.RegularDescent

theorem regular_value {a b c r s t : ℕ} (hr : r^2=a*b+1)
    (hs : s^2=a*c+1) (ht : t^2=b*c+1) :
    regularExtension a b c = a+b+c+2*a*b*c+2*r*s*t := by
  have h : (a*b+1)*(a*c+1)*(b*c+1) = (r*s*t)^2 := by
    rw [← hr, ← hs, ← ht]
    ring
  simp only [regularExtension,h,Nat.sqrt_eq']
  ring

theorem regular_growth {a b c : ℕ} (ha : 0 < a) :
    4*a*b*c  <  regularExtension a b c := by
  have h : (a*b*c)^2  ≤  (a*b+1)*(a*c+1)*(b*c+1) := calc
    _ = (a*b)*(a*c)*(b*c) := by ring
    _  ≤  _ := by gcongr  <;> omega
  have hs := Nat.sqrt_le_sqrt h
  rw [Nat.sqrt_eq'] at hs
  unfold regularExtension
  nlinarith only [hs,ha,Nat.zero_le b,Nat.zero_le c]

private theorem descent_algebra {a b c r s t : ℤ} (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hr : r^2=a*b+1) (hs : s^2=a*c+1) (ht : t^2=b*c+1) :
    let e := a+b+c+2*a*b*c-2*r*s*t
    let u := r*s-a*t
    let v := r*t-b*s
    0 ≤ e ∧ 0 < u ∧ 0 < v ∧ u^2=a*e+1 ∧ v^2=b*e+1 ∧
      c=a+b+e+2*a*b*e+2*r*u*v := by
  dsimp only
  have hb : 0 < b := ha.trans_le hab
  have hc : 0 < c := hb.trans_le hbc
  have hU : (a*t)^2  <  (r*s)^2 := by
    rw [mul_pow,mul_pow,hr,hs,ht]
    nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hab),mul_pos ha hc]
  have hV : (b*s)^2  <  (r*t)^2 := by
    rw [mul_pow,mul_pow,hr,hs,ht]
    nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr hbc),mul_pos ha hb]
  have hu : 0 < r*s-a*t := by
    by_contra! hh
    exact (not_le_of_gt hU) (pow_le_pow_left₀ (mul_nonneg hr0 hs0) (by omega) 2)
  have hv : 0 < r*t-b*s := by
    by_contra! hh
    exact (not_le_of_gt hV) (pow_le_pow_left₀ (mul_nonneg hr0 ht0) (by omega) 2)
  have h1 : (r*s-a*t)^2=a*(a+b+c+2*a*b*c-2*r*s*t)+1 := calc
    _ = r^2*s^2+a^2*t^2-2*r*s*a*t := by ring
    _ = _ := by rw [hr,hs,ht]; ring
  have h2 : (r*t-b*s)^2=b*(a+b+c+2*a*b*c-2*r*s*t)+1 := calc
    _ = r^2*t^2+b^2*s^2-2*r*t*b*s := by ring
    _ = _ := by rw [hr,hs,ht]; ring
  have h0 : 0 ≤ a+b+c+2*a*b*c-2*r*s*t := by
    by_contra! h
    have neg := mul_neg_of_pos_of_neg ha h
    have one : 1 ≤ (r*s-a*t)^2 := by simpa using pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) hu 2
    omega
  refine ⟨h0,hu,hv,h1,h2,?_⟩
  have huv : 2*r*(r*s-a*t)*(r*t-b*s) =
      2*r*s*t*(r^2+a*b)-2*r^2*(b*s^2+a*t^2) := by ring
  rw [huv,hr,hs,ht]
  ring


/-- Each third entry above the fixed pair is the upper regular extension of a much
smaller nonnegative predecessor. The predecessor may be zero. -/
theorem predecessor {a b c r s t : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b < c)
    (hr : r^2=a*b+1) (hs : s^2=a*c+1) (ht : t^2=b*c+1) :
    ∃ e u v : ℕ, u^2=a*e+1 ∧ v^2=b*e+1 ∧ c=regularExtension a b e ∧ 4*a*b*e < c := by
  obtain ⟨he,hu,hv,h1,h2,h3⟩ := descent_algebra (a := (a:ℤ)) (b := (b:ℤ))
    (c := (c:ℤ)) (r := (r:ℤ)) (s := (s:ℤ)) (t := (t:ℤ))
    (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hbc.le)
    (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hr) (by exact_mod_cast hs) (by exact_mod_cast ht)
  lift (↑a+↑b+↑c+2*(↑a:ℤ)*↑b*↑c-2*(↑r:ℤ)*↑s*↑t) to ℕ using he with e he'
  lift ((↑r:ℤ)*↑s-↑a*↑t) to ℕ using hu.le with u hu'
  lift ((↑r:ℤ)*↑t-↑b*↑s) to ℕ using hv.le with v hv'
  have H1 : u^2=a*e+1 := by exact_mod_cast h1
  have H2 : v^2=b*e+1 := by exact_mod_cast h2
  have H3 : c=regularExtension a b e := by
    rw [regular_value hr H1 H2]
    exact_mod_cast h3
  exact ⟨e,u,v,H1,H2,H3,H3 ▸ regular_growth ha⟩

end DiophantineTuple.RegularDescent
#print axioms DiophantineTuple.RegularDescent.regular_value
#print axioms DiophantineTuple.RegularDescent.regular_growth
#print axioms DiophantineTuple.RegularDescent.predecessor
