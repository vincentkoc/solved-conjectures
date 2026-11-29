import Green53PeelingPatternCounts

/-! # Logarithmic radius loss and squared-logarithmic counting cost -/

open scoped Pointwise

namespace Green53ThinBasisPeeling
open Finset Green53SparseFrameReadings
open scoped Classical
variable {I J P : Type*} [Fintype I] [Fintype J] [Fintype P]

theorem log_cost (B K m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, (depth B K n:ℝ) ≤ C*(1+Real.log (n+1)) ∧
      ((signDen m (2*(B*K)) n ^ depth B K n : ℕ):ℝ) ≤ Real.exp (C*(1+Real.log (n+1))^2) := by
  let D := 2*(B*K)
  let q := m*(2*D)
  let V := 4*2^(2^q)*(4*(q+1)+1)^q
  let p := peelCost B K
  let r := Real.log ((p:ℝ)/((p-1:ℕ):ℝ))
  have vp : 0<V := by dsimp [V]; positivity
  have pp : 1<p := by dsimp [p,peelCost]; omega
  have rp : 0<r := by
    apply Real.log_pos
    apply (one_lt_div (by exact_mod_cast (show 0<p-1 by omega))).mpr
    exact_mod_cast (show p-1<p by omega)
  have vl : 0≤Real.log (V:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤V by omega))
  let A := 2+1/r
  let Q := 1+Real.log (V:ℝ)+(q:ℝ)
  have ap : 0<A := by dsimp [A]; positivity
  have qp : 1≤Q := by dsimp [Q]; linarith only [vl,Nat.cast_nonneg (α:=ℝ) q]
  refine ⟨A*Q,by positivity,?_⟩
  intro n
  let z := Real.log ((n:ℝ)+1)
  have zp : 0≤z := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have zz : 0≤1+z := by positivity
  have ce := Nat.ceil_lt_add_one (div_nonneg zp rp.le)
  have dl : (depth B K n:ℝ) ≤ A*(1+z) := by
    change ((1+⌈z/r⌉₊:ℕ):ℝ) ≤ (2+1/r)*(1+z)
    push_cast
    simp only [div_eq_mul_inv,one_mul] at ce ⊢
    nlinarith [inv_pos.mpr rp]
  have major : signDen m D n ≤ V*(n+1)^q := by
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.sqrt_le_self n) 1) _
  have sd : 0<signDen m D n := by dsimp [signDen]; positivity
  have c1 : (0:ℝ)<V := by exact_mod_cast vp
  have sl := Real.log_le_log (by exact_mod_cast sd) (show (signDen m D n:ℝ)≤(V:ℝ)*((n:ℝ)+1)^q by exact_mod_cast major)
  rw [Real.log_mul c1.ne' (by positivity),Real.log_pow] at sl
  have lin : Real.log (signDen m D n:ℝ) ≤ Q*(1+z) := by
    dsimp only [Q]
    change Real.log (signDen m D n:ℝ) ≤ Real.log (V:ℝ)+(q:ℝ)*z at sl
    nlinarith [mul_nonneg vl zp]
  have prod := mul_le_mul dl lin (Real.log_nonneg (by exact_mod_cast (show 1 ≤ signDen m D n by omega))) (mul_nonneg ap.le zz)
  refine ⟨dl.trans ?_,?_⟩
  · change A*(1+z) ≤ A*Q*(1+z)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ap.le qp) zz
  · change ((signDen m D n ^ depth B K n:ℕ):ℝ) ≤ Real.exp (A*Q*(1+z)^2)
    push_cast
    rw [←Real.exp_log (show 0<((signDen m D n:ℝ)^depth B K n) by positivity),Real.exp_le_exp,Real.log_pow]
    exact prod.trans_eq (by ring)
end Green53ThinBasisPeeling

#print axioms Green53ThinBasisPeeling.log_cost
