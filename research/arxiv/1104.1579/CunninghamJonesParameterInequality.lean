import CunninghamJonesDistinctUnitRatios
import CunninghamJonesRootScale
import CunninghamJonesUnitHeightScale
import CunninghamJonesGyoryArchimedean

/-! An exponentially large quantity must be bounded by a fixed polynomial at any reducible parameter. -/
namespace CunninghamChain.JonesUnitEquations
open Polynomial Height
open scoped Polynomial
noncomputable section

theorem parameter_inequality {j t b N : ℕ} {σ : Tower j →+* ℂ}
    (input : ArchimedeanInput σ N) (hj : 0<j) (odd : Odd t) (hb : 2≤b) (ht : b*j+j+1≤t)
    (red : ¬Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ))) :
    2^b≤4*2^j*(ratioScale j*(t+1))^(2*N) := by
  obtain ⟨A,B,ma,mb,fac,pos,small⟩:=(short_split hj).mp red
  have lt : A.natDegree<j := by omega
  obtain ⟨i,h,diff⟩:=unequal_nodes pos lt
  let u:=aeval (point i) A/aeval (point h) A
  obtain ⟨nz,sunit⟩:=factor_quotient_unit hj odd fac i h
  have den : aeval (point h) A≠0 := (factor_unit hj odd (node_eq_int h) fac).1
  have hu : u≠1 := fun e=>diff ((div_eq_one_iff_eq den).mp e)
  have low:=unit_separation input nz sunit hu
  have high:=close_factor hb hj ht odd ma fac i h σ
  have hr:=ratio_height mb lt fac i h
  change 1≤‖σ u-1‖*(2+2*logHeight₁ u)^(2*N) at low
  change ‖σ u-1‖≤_ at high
  change 2+2*logHeight₁ u≤_ at hr
  have powle : (2:ℝ)^A.natDegree-1≤2^j :=
    (sub_le_self _ (by norm_num)).trans (pow_le_pow_right₀ (by norm_num) lt.le)
  have high':=high.trans (mul_le_mul_of_nonneg_left powle (by positivity))
  have all:=low.trans (mul_le_mul high' (pow_le_pow_left₀ (by positivity) hr _)
    (by positivity) (by positivity))
  have posb : 0<(2:ℝ)^b := by positivity
  have e : (4/(2:ℝ)^b*2^j)*((ratioScale j:ℝ)*(t+1))^(2*N)=
      (4*2^j*((ratioScale j:ℝ)*(t+1))^(2*N))/(2:ℝ)^b := by ring
  rw [e,le_div_iff₀ posb,one_mul] at all
  exact_mod_cast all

#print axioms parameter_inequality
end
end CunninghamChain.JonesUnitEquations
