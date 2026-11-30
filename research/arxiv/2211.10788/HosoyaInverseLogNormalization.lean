import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Ordinary count normalization against the actual prime population. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Real

theorem prime_population_precision {x L D A P F C : ℝ} (a : ℕ)
    (xp : 0<x) (lp : 50≤L) (dp : 0<D) (one : 1≤A)
    (den : x ≤ 2*P*L)
    (mass : |D*C-A*P| ≤ (log 2)⁻¹*(11*A+1)*(x/L^(a+2)))
    (changeCount : D*|F-C| ≤ x/L^(a+2)) :
    |(F/P)/(A/D)-1| ≤ 1/L^a := by
  have lpos : 0<L := by linarith
  have pp : 0<P := by by_contra! z;nlinarith only [xp,den,mul_nonpos_of_nonpos_of_nonneg z lpos.le]
  have ap : 0<A := by linarith
  have e0 : 0≤x/L^(a+2) := by positivity
  have l2 : (log 2)⁻¹≤2 := (inv_le_comm₀ (log_pos (by norm_num)) (by norm_num)).mpr (by linarith [Real.log_two_gt_d9])
  have mag := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l2 (by positivity : 0≤11*A+1)) e0
  have tri := abs_add_le (D*C-A*P) (D*(F-C))
  rw [show D*C-A*P+D*(F-C)=D*F-A*P by ring,abs_mul,abs_of_pos dp] at tri
  have main : |D*F-A*P|≤25*A*(x/L^(a+2)) := by
    nlinarith only [tri,changeCount,mass,mag,mul_le_mul_of_nonneg_right one e0]
  have id : (F/P)/(A/D)-1=(D*F-A*P)/(A*P) := by field_simp
  rw [id,abs_div,abs_of_pos (mul_pos ap pp),div_le_div_iff₀ (mul_pos ap pp) (pow_pos lpos _),one_mul]
  have clean : 25*A*x≤ A*P*L^2 := by
    have q := mul_le_mul_of_nonneg_left den (by positivity : 0≤25*A)
    have w := mul_le_mul_of_nonneg_right lp (by positivity : 0≤A*P*L)
    nlinarith only [q,w]
  have canc : (x/L^(a+2))*L^a=x/L^2 := by rw [pow_add];field_simp
  calc _ ≤ (25*A*(x/L^(a+2)))*L^a := mul_le_mul_of_nonneg_right main (pow_nonneg lpos.le _)
       _ = (25*A*x)/L^2 := by rw [mul_assoc,canc];ring
       _ ≤ _ := (div_le_iff₀ (pow_pos lpos _)).mpr clean

theorem bank_correction_paid {M Q K S L E : ℝ} (mn : 0≤M) (le : M≤Q) (k0 : 0≤K)
    (lk : K≤M+11+2*L/log 2) (sn : 0≤S) (ln : 0≤L)
    (budget : (Q+1)^3*(20+1)*(S+1)*(1+L)≤E) :
    M^2*K≤E := by
  have qo : 1≤Q+1 := by linarith
  have half : 1/2≤log (2:ℝ) := by linarith [Real.log_two_gt_d9]
  have frac : 2*L/log 2≤4*L := by
    apply (div_le_iff₀ (by positivity : 0<log (2:ℝ))).mpr
    nlinarith only [mul_le_mul_of_nonneg_right half ln]
  have h : K≤(Q+1)*(21*(1+L)) := by nlinarith only [lk,frac,le,mn,ln,mul_nonneg (mn.trans le) ln]
  have mb := pow_le_pow_left₀ mn (by linarith : M≤Q+1) 2
  have err := mul_le_mul mb h k0 (sq_nonneg _)
  have paid := mul_le_mul_of_nonneg_right (by linarith : 1≤S+1) (by positivity : 0≤(Q+1)^3*21*(1+L))
  nlinarith only [err,paid,budget]

#print axioms prime_population_precision
#print axioms bank_correction_paid
end Arxiv.«2211.10788».PrimeRotation
