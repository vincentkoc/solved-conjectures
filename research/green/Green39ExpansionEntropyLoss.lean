import Green39MaskProbabilityDecay
import Green39MaskParameterBounds

/-! # The entropy cost of the expansion and shadow catalogues -/

open Real Green39MaskParameterBounds

namespace Green39ExpansionEntropyLoss

theorem integer_cost (p j u : ℕ) (pp : 1 ≤ p) (short : j ≤ p) :
    p*((j+1)*(2*p^(2*j))*((p+1)*p^u))*(p+1)  ≤  (p+1)^(2*j+u+5) := by
  calc
    _  ≤  (p+1)*(((p+1)*((p+1)*(p+1)^(2*j)))*((p+1)*(p+1)^u))*(p+1) := by gcongr <;> omega
    _ = _ := by rw [pow_add,pow_add];ring

theorem abundance {a h : ℝ} (ap : 0<a) (hp : 0 ≤ h) (ready : 2457600/a^4 ≤ h) :
    400*h^3  ≤  exp (a*h/4) := by
  have lo := (div_le_iff₀ (pow_pos ap 4)).mp ready
  have mul := mul_le_mul_of_nonneg_right lo (pow_nonneg hp 3)
  have upper := pow_div_factorial_le_exp (a*h/4) (show 0 ≤ a*h/4 by positivity) 4
  norm_num [Nat.factorial] at upper
  linarith only [mul,upper]

theorem accumulate {a h x n η : ℝ} (hp : 0<h) (en : 0 ≤ η)
    (windows : x ≤ 4*n*h) (mean : exp (a*h/4)=x*η) (many : 400*h^3 ≤ exp (a*h/4)) :
    100*h^2 ≤ n*η := by
  have c := mul_le_mul_of_nonneg_right windows en
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith only [mean,many,c]

theorem total {p k j u : ℕ} {h x : ℝ} (hk : 6 ≤ k) (sq : p < (k+1)^2) (pp : 1 ≤ p)
    (jp : j ≤ p) (scale : exp h=k) (hl : 2 ≤ h) (runs : (j:ℝ) ≤ 4*h) (marks : (u:ℝ) ≤ h)
    (gain : 100*h^2 ≤ x) :
    (p:ℝ)*(((j+1)*(2*p^(2*j))*((p+1)*p^u):ℕ)*(((p:ℝ)+1)*exp (-x)))  ≤  exp (-h) := by
  have lim : (p+1:ℝ) ≤ (k:ℝ)^3 := by
    have sqR : (p:ℝ)<((k:ℝ)+1)^2 := by exact_mod_cast sq
    have k6 : (6:ℝ) ≤ k := by exact_mod_cast hk
    have t := mul_le_mul_of_nonneg_right k6 (sq_nonneg (k:ℝ))
    nlinarith only [sqR,k6,t,sq_nonneg ((k:ℝ)-3)]
  have per : ((p+1:ℕ):ℝ) ≤ exp (3*h) := by
    push_cast
    rw [show (3:ℝ)=(3:ℕ) by norm_num,exp_nat_mul,scale]
    exact lim
  have int := integer_cost p j u pp jp
  have ent : ((p*((j+1)*(2*p^(2*j))*((p+1)*p^u))*(p+1):ℕ):ℝ) ≤ exp (40*h^2) := by
    refine (Nat.cast_le.mpr int).trans ?_
    push_cast only [Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) per _).trans ?_
    rw [←exp_nat_mul]
    apply exp_le_exp.mpr
    push_cast
    have a := mul_le_mul_of_nonneg_right runs (show 0 ≤ h by linarith)
    have b := mul_le_mul_of_nonneg_right marks (show 0 ≤ h by linarith)
    nlinarith only [a,b,hl,mul_le_mul_of_nonneg_right hl (show 0 ≤ h by linarith)]
  calc
    _ = ((p*((j+1)*(2*p^(2*j))*((p+1)*p^u))*(p+1):ℕ):ℝ)*exp (-x) := by push_cast;ring
    _  ≤  exp (40*h^2)*exp (-x) := mul_le_mul_of_nonneg_right ent (exp_pos _).le
    _ = exp (40*h^2-x) := by rw [sub_eq_add_neg,exp_add]
    _  ≤  _ := exp_le_exp.mpr (by nlinarith only [gain,hl,mul_le_mul_of_nonneg_right hl (show 0 ≤ h by linarith)])

#print axioms integer_cost
#print axioms abundance
#print axioms accumulate
#print axioms total

end Green39ExpansionEntropyLoss
