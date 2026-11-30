import FormalConjectures.Wikipedia.LehmerMahlerMeasureProblem
import Mathlib.Analysis.MeanInequalities

/-! Normalized root factors in the Schinzel–Garza inequality. -/
noncomputable section
open Real
namespace LehmerMahlerMeasureProblem.RealRootBounds

def envelope (z : ℂ) : ℝ := max 1 ‖z‖

def radial (z : ℂ) : ℝ := ‖z‖ / (envelope z)^2

def defect (z : ℂ) : ℝ := ‖1-z^2‖ / (envelope z)^2

theorem envelope_one (z : ℂ) : 1 ≤ envelope z := le_max_left _ _

theorem radial_mem (z : ℂ) : 0 ≤ radial z ∧ radial z ≤ 1 := by
  have one := envelope_one z
  have big : ‖z‖ ≤ envelope z := le_max_right _ _
  have pos : 0 < envelope z := by linarith
  refine ⟨by unfold radial;positivity,?_⟩
  unfold radial
  apply (div_le_one (by positivity)).mpr
  nlinarith only [one,big,mul_le_mul_of_nonneg_right one pos.le]

theorem defect_bound (z : ℂ) : 0 ≤ defect z ∧ defect z ≤ 2 := by
  have h := envelope_one z
  have ep : 0 < envelope z := by linarith
  have b : ‖z‖ ≤ envelope z := le_max_right _ _
  have tr := norm_sub_le (1:ℂ) (z^2)
  rw [norm_one,norm_pow] at tr
  refine ⟨by unfold defect;positivity,?_⟩
  unfold defect
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [tr,mul_self_le_mul_self (norm_nonneg z) b,
    mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) h]

theorem defect_real (x : ℝ) : defect (x:ℂ)=1-(radial (x:ℂ))^2 := by
  have realNorm : ‖(1:ℂ)-(x:ℂ)^2‖=|1-x^2| := by
    rw [←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  simp only [defect,radial,envelope,realNorm,Complex.norm_real,Real.norm_eq_abs]
  by_cases small : |x| ≤ 1
  · have sqle := mul_self_le_mul_self (abs_nonneg x) small
    rw [max_eq_left small,abs_of_nonneg (by nlinarith [sq_abs x] : 0≤1-x^2)]
    simp [sq_abs]
  · have pos : 0 < |x| := by linarith only [lt_of_not_ge small]
    have lower := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) (le_of_not_ge small)
    rw [max_eq_right (le_of_not_ge small),abs_of_nonpos (by nlinarith [sq_abs x] : 1-x^2≤0)]
    field_simp
    nlinarith only [sq_abs x]

#print axioms LehmerMahlerMeasureProblem.RealRootBounds.envelope_one
#print axioms LehmerMahlerMeasureProblem.RealRootBounds.radial_mem
#print axioms LehmerMahlerMeasureProblem.RealRootBounds.defect_bound
#print axioms LehmerMahlerMeasureProblem.RealRootBounds.defect_real
end LehmerMahlerMeasureProblem.RealRootBounds
end

/-! The evaluations at three integers control products of normalized factors over all roots. -/
noncomputable section
open Polynomial Finset
namespace LehmerMahlerMeasureProblem.RealRootBounds

abbrev complexification (f : ℤ[X]) := f.map (algebraMap ℤ ℂ)
def rootList (f : ℤ[X]) : List ℂ := (complexification f).roots.toList
def rootAt (f : ℤ[X]) (i : Fin (rootList f).length) : ℂ := (rootList f)[i.val]

theorem product_roots {G : Type*} [CommMonoid G] (f : ℤ[X]) (g : ℂ → G) :
    (∏ i, g (rootAt f i)) = ((complexification f).roots.map g).prod := by
  rw [←Fin.prod_ofFn]
  unfold rootAt
  rw [List.ofFn_getElem_eq_map,rootList,Multiset.prod_map_toList]

theorem evaluation_product (f : ℤ[X]) (x : ℤ) :
    ‖((f.eval x : ℤ) : ℂ)‖ =
      ‖(complexification f).leadingCoeff‖ * ∏ i, ‖(x:ℂ)-rootAt f i‖ := by
  have e := ((IsAlgClosed.splits (complexification f)).eval_eq_prod_roots (x:ℂ))
  rw [←product_roots f (fun z => (x:ℂ)-z)] at e
  change (f.map (algebraMap ℤ ℂ)).eval ((algebraMap ℤ ℂ) x) = _ at e
  rw [Polynomial.eval_map_apply] at e
  rw [show (algebraMap ℤ ℂ) (f.eval x) = ((f.eval x:ℤ):ℂ) by simp] at e
  simpa only [norm_mul,norm_prod] using congrArg (fun z : ℂ => ‖z‖) e

theorem measure_product (f : ℤ[X]) : mahlerMeasureZ f =
    ‖(complexification f).leadingCoeff‖ * ∏ i, envelope (rootAt f i) := by
  rw [product_roots];rfl

private theorem one_le_norm_int {z : ℤ} (hz : z≠0) : 1 ≤ ‖(z:ℂ)‖ := by
  rw [Complex.norm_intCast,←Int.cast_abs]
  exact_mod_cast (show (1:ℤ) ≤ |z| by rcases lt_or_gt_of_ne hz with h|h <;>
    simp [abs_of_neg,abs_of_pos,h] <;> omega)

theorem integer_products (f : ℤ[X]) (h0 : f.eval 0≠0) (hp : f.eval 1≠0) (hm : f.eval (-1)≠0) :
    1 ≤ mahlerMeasureZ f ^ 2 * ∏ i, radial (rootAt f i) ∧
    1 ≤ mahlerMeasureZ f ^ 2 * ∏ i, defect (rootAt f i) := by
  let L := ‖(complexification f).leadingCoeff‖
  let P := ∏ i, envelope (rootAt f i)
  have pos : 0<P := Finset.prod_pos fun i _ => lt_of_lt_of_le zero_lt_one (envelope_one _)
  have nf : f≠0 := by rintro rfl;simp at h0
  have lead : (complexification f).leadingCoeff = (f.leadingCoeff:ℂ) :=
    Polynomial.leadingCoeff_map_of_injective (Int.cast_injective (α:=ℂ)) f
  have lge : 1≤L := by dsimp [L];rw [lead];exact one_le_norm_int (Polynomial.leadingCoeff_ne_zero.mpr nf)
  have z := evaluation_product f 0
  simp only [Int.cast_zero,zero_sub,norm_neg] at z
  have lo : 1 ≤ L * ∏ i, ‖rootAt f i‖ := z ▸ one_le_norm_int h0
  have e : mahlerMeasureZ f=L*P := measure_product f
  have cancel (z : ℝ) : L^2*P^2*(z/P^2)=L^2*z := by field_simp [pos.ne']
  constructor
  · simp only [radial,Finset.prod_div_distrib,Finset.prod_pow,e,mul_pow]
    change 1 ≤ L^2*P^2*((∏ i, ‖rootAt f i‖)/P^2)
    rw [cancel]
    have increase := mul_le_mul_of_nonneg_right lge (zero_le_one.trans lo)
    nlinarith only [lo,increase]
  · have ep := evaluation_product f 1
    have em := evaluation_product f (-1)
    simp only [Int.cast_one,Int.cast_neg] at ep em
    have lp := one_le_norm_int hp
    have lm := one_le_norm_int hm
    rw [ep] at lp
    rw [em] at lm
    have both := mul_le_mul lp lm (by norm_num) (by positivity)
    have factors (z : ℂ) : ‖1-z^2‖ = ‖1-z‖*‖-1-z‖ := by
      rw [←norm_mul,show (1-z)*(-1-z)=-(1-z^2) by ring,norm_neg]
    simp only [defect,factors,Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_pow,e,mul_pow]
    change 1 ≤ L^2*P^2*(_/P^2)
    rw [cancel]
    dsimp only [L] at *
    nlinarith only [both]

#print axioms LehmerMahlerMeasureProblem.RealRootBounds.product_roots
#print axioms LehmerMahlerMeasureProblem.RealRootBounds.evaluation_product
#print axioms LehmerMahlerMeasureProblem.RealRootBounds.measure_product
#print axioms LehmerMahlerMeasureProblem.RealRootBounds.integer_products
end LehmerMahlerMeasureProblem.RealRootBounds
end
