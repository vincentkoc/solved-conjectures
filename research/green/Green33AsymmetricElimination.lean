import Green33AsymmetricCertificate

/-! Normalize the three finite inequalities and eliminate the fraction u/(u+D). -/
namespace Green33AsymmetricGap

/-- The order hypothesis controls the second moment of the largest nonzero difference. -/
theorem normalized_cap {k g u D a : ℝ} (b : Bounds k g u D) (upper : g≤a*k) :
    D^2/k≤2*(a+D/k+u/k+2/k) := by
  have kp : 0<k := by linarith [b.labels,b.positive]
  apply (div_le_iff₀ kp).mpr
  have eq : 2*(a+D/k+u/k+2/k)*k=2*(a*k+D+u+2) := by field_simp
  rw [eq]
  nlinarith only [b.localized,upper]

theorem normalized_core {k g u D a : ℝ} (b : Bounds k g u D) (upper : g≤a*k) :
    2≤(a/u+5*(u/k)+2/k/u)+2*(u*D/k) := by
  have kp : 0<k := by linarith [b.labels,b.positive]
  have up : 0<u := by linarith [b.positive]
  have div := div_le_div_of_nonneg_right (b.core.trans
    (show g+(2*D+5)*u^2+2≤a*k+(2*D+5)*u^2+2 by linarith)) (mul_nonneg kp.le up.le)
  calc
    2 = 2*k*u/(k*u) := by field_simp
    _ ≤ _ := div
    _ = _ := by field_simp <;> ring

/-- A finite error bound for the polynomial 2+3a−4a². Each term on the
right vanishes along a counterexample sequence with normalized deficit at most a<2. -/
theorem eliminate {k g u D a : ℝ} (b : Bounds k g u D) (an : 0≤a) (upper : g≤a*k) :
    let e₀ := (a/u+5*(u/k)+2/k/u)/2+2*(D/k+u/k+2/k)
    let e₁ := u/k+3/k+a/u+3*(u/k+2/k)
    2+3*a-4*a^2≤a*e₀+(1+2*a)*e₁ := by
  let w := u/(u+D)
  let E := a/u+5*(u/k)+2/k/u
  let F := u/k+2/k
  let e₀ := E/2+2*(D/k+u/k+2/k)
  let e₁ := u/k+3/k+a/u+3*F
  have up : 0<u := by linarith [b.positive]
  have kp : 0<k := by linarith [b.positive,b.labels]
  have dn := b.d_nonneg
  have sp : 0<u+D := by linarith
  have wn : 0≤w := div_nonneg up.le sp.le
  have wl : w≤1 := (div_le_one sp).mpr (by linarith)
  have en : 0≤E := by dsimp [E];positivity
  have fn : 0≤F := by dsimp [F];positivity
  have frac : u*D/k*(1-w)=w*(D^2/k) := by dsimp [w];field_simp;ring
  have cs := mul_le_mul_of_nonneg_right (normalized_core b upper) (sub_nonneg.mpr wl)
  change 2*(1-w)≤(E+2*(u*D/k))*(1-w) at cs
  have ds := mul_le_mul_of_nonneg_left (normalized_cap b upper) wn
  have cost : E*(1-w)≤E := by nlinarith only [mul_nonneg en wn]
  have dd := mul_nonneg (sub_nonneg.mpr wl)
    (show 0≤D/k+u/k+2/k by positivity)
  have first : 1≤(1+2*a)*w+e₀ := by
    dsimp only [e₀]
    nlinarith only [cs,frac,ds,cost,dd]
  have coeff : 0≤u+2*D+1 := by positivity
  have mx := b.moment.trans (mul_le_mul_of_nonneg_left (show g+u+2≤a*k+u+2 by linarith) coeff)
  have norm : 2-u/k-3/k≤(2-w+1/(u+D))*(a+F) := by
    have z := div_le_div_of_nonneg_right mx (mul_nonneg sp.le kp.le)
    calc
      2-u/k-3/k = (u+D)*(2*k-u-3)/((u+D)*k) := by field_simp <;> ring
      _ ≤ _ := z
      _ = _ := by dsimp only [w,F];field_simp <;> ring
  have inv : 1/(u+D)≤1/u := one_div_le_one_div_of_le up (by linarith)
  have ig : 1/(u+D)≤1 := by apply (div_le_one sp).mpr;linarith [b.positive]
  have ac := mul_le_mul_of_nonneg_left inv an
  have fc := mul_le_mul_of_nonneg_right (show 2-w+1/(u+D)≤3 by linarith) fn
  have second : 2+a*w≤2*a+e₁ := by
    dsimp only [e₁]
    simp only [div_eq_mul_inv,one_mul] at norm ac fc ⊢
    linarith only [show (2-w+(u+D)⁻¹)*(a+F)=2*a-w*a+a*(u+D)⁻¹+(2-w+(u+D)⁻¹)*F by ring,norm,ac,fc,show w*a=a*w by ring]
  have x := mul_le_mul_of_nonneg_left first an
  have y := mul_le_mul_of_nonneg_left second (show 0≤1+2*a by positivity)
  change 2+3*a-4*a^2≤a*e₀+(1+2*a)*e₁
  nlinarith only [x,y]

#print axioms normalized_cap
#print axioms normalized_core
#print axioms eliminate
end Green33AsymmetricGap
