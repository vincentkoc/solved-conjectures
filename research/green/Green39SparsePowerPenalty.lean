import Green39PowerSliceSizes
import Green39NewmanSliceTail
import Green39TripleEntropy

/-! # Bernoulli miss probability on complementary power scales -/

open Real Filter Topology Green39PowerSliceSizes Green39NewmanSliceTail Green39TripleEntropy

namespace Green39SparsePowerPenalty

theorem mass_bound {N k m : ℕ} {x y d b : ℝ}
    (np : 0<(N:ℝ)) (xp : 0<x) (mp : (0:ℝ) < m)
    (dp : 0<d) (db : d<b) (ax : (k:ℝ)≤x)
    (xy : x*y=N) (budget : (m:ℝ)≤d*y) (slack : b ≤ (b-d)*y) :
    x*exp (-b)/d ≤ exponent N k m := by
  have bp := dp.trans db
  have save : b*(k:ℝ) ≤ (b-d)*N := by nlinarith only [mul_le_mul_of_nonneg_left ax bp.le,mul_le_mul_of_nonneg_left slack xp.le,congrArg (fun t : ℝ => (b-d)*t) xy]
  have den : 0<(N:ℝ)-k := by
    apply pos_of_mul_pos_right (a:=b) _ bp.le
    nlinarith only [save,mul_pos dp np]
  let q := 1-(k:ℝ)/N
  have qp : 0<q := sub_pos.mpr ((div_lt_one np).mpr (by linarith only [den]))
  have qeq : q=((N:ℝ)-k)/N := by unfold q;field_simp
  have loglow := one_sub_inv_le_log_of_pos qp
  have ident : 1-q⁻¹ = -(k:ℝ)/(N-k) := by rw [qeq];field_simp [den.ne'];ring
  rw [ident] at loglow
  have budget' : (k:ℝ)*m ≤ x*(d*y) := mul_le_mul ax budget mp.le xp.le
  have ratio : (k:ℝ)*m ≤ b*(N-k) := by
    nlinarith only [budget',save,congrArg (fun t : ℝ => d*t) xy]
  have rat : -b ≤ (m:ℝ)*(-(k:ℝ)/(N-k)) := by
    calc
      _ ≤ -((k:ℝ)*m)/(N-k) := (le_div_iff₀ den).mpr (by nlinarith only [ratio])
      _ = _ := by ring
  have pw : exp (-b) ≤ q^m := by
    have e := rat.trans (mul_le_mul_of_nonneg_left loglow mp.le)
    simpa only [exp_nat_mul,exp_log qp] using exp_le_exp.mpr e
  change x*exp (-b)/d ≤ (N:ℝ)*q^m/m
  apply (div_le_div_iff₀ dp mp).mpr
  nlinarith only [mul_le_mul_of_nonneg_left budget (mul_pos xp (exp_pos (-b))).le,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pw np.le) dp.le,congrArg (fun t : ℝ => t*exp (-b)*d) xy]

theorem rates {θ d b : ℝ} (tp : 0<θ) (half : θ≤1/2) (dp : 0<d) (db : d<b) (one : d≤1) :
    ∀ᶠ N : ℕ in atTop, let k := count θ N
      let m := Green39PowerSliceSizes.budget θ d N
      0 < m ∧ m≤N ∧ k<N ∧
      exp ((θ-b)*log N)/log N ≤ exponent N k m := by
  have top : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have qtop := (tendsto_rpow_atTop (show 0<1-θ by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [sizes tp half,qtop.eventually_ge_atTop (b/(b-d)),qtop.eventually_ge_atTop (2:ℝ),
    top.eventually_ge_atTop (1/d),top.eventually_ge_atTop (1:ℝ),top.eventually (polynomial_domination (C:=d) tp dp 1)] with N g hsl ybig big zz slow
  let x := (N:ℝ)^θ
  let y := (N:ℝ)^(1-θ)
  let z := log (N:ℝ)
  let k := count θ N
  let m := Green39PowerSliceSizes.budget θ d N
  have nn : 0<(N:ℝ) := by exact_mod_cast (show 0<N from (by have := g.order;omega))
  have xp : 0<x := rpow_pos_of_pos nn _
  have yp : 0<y := rpow_pos_of_pos nn _
  have zp : 0<z := zero_lt_one.trans_le zz
  have xy : x*y=N := product nn θ
  have xe : x=exp (θ*z) := by unfold x z;rw [rpow_def_of_pos nn,mul_comm]
  have ax : (k:ℝ)≤x := Nat.floor_le xp.le
  have yz : (2:ℝ)≤y := ybig
  have many := (div_le_iff₀ dp).mp big
  have large : 1≤d*y*z := by nlinarith only [many,mul_le_mul_of_nonneg_right yz (mul_pos dp zp).le]
  have floor : (m:ℝ)≤d*y*z := Nat.floor_le (mul_pos (mul_pos dp yp) zp).le
  have fit : (m:ℝ)≤N := by
    have bound : d*z≤x := by rw [xe];simpa only [pow_one] using slow
    nlinarith only [mul_le_mul_of_nonneg_right bound yp.le,xy,floor]
  have pos : 0 < m := Nat.floor_pos.mpr large
  have small : (k:ℝ)<N := by nlinarith only [xy,ax,mul_le_mul_of_nonneg_left yz xp.le,xp]
  have hsl' : b/(b-d) ≤ y := hsl
  have hsl'' : b ≤ (b-d)*y := by rw [mul_comm];exact (div_le_iff₀ (sub_pos.mpr db)).mp hsl'
  refine ⟨pos,by exact_mod_cast fit,by exact_mod_cast small,?_⟩
  have tail := mass_bound nn xp (by exact_mod_cast pos) (mul_pos dp zp) (mul_lt_mul_of_pos_right db zp) ax xy
    (show (m:ℝ) ≤ d*z*y by nlinarith only [floor]) (by nlinarith only [mul_le_mul_of_nonneg_right hsl'' zp.le])
  apply le_trans _ tail
  rw [show exp ((θ-b)*z)=x*exp (-(b*z)) by rw [xe,←exp_add];congr 1;ring]
  exact div_le_div_of_nonneg_left (mul_pos xp (exp_pos _)).le (mul_pos dp zp) (by simpa only [one_mul] using mul_le_mul_of_nonneg_right one zp.le)

#print axioms mass_bound
#print axioms rates

end Green39SparsePowerPenalty
