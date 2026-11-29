import Erdos840AutoconvolutionStrips
import Erdos840AutoconvolutionBoxes
import FormalConjectures.GreensOpenProblems.«35»

/-! Finite transfer from excess unordered integer sums to Green's unit-interval density predicate. -/
namespace Erdos840Green35
open Finset MeasureTheory
open scoped Pointwise Convolution ENNReal

private theorem strip_sum (A : Finset ℕ) (L x : ℝ) (pos : 0<L) (h : ℕ) :
    (∑ p∈A×ˢA,box (h/L) ((p.1+p.2:ℕ)/L) x)≤
      2*((h:ℝ)+(((A.card+1).choose 2-(A+A).card:ℕ):ℝ)) := by
  classical
  let P := A×ˢA
  let test (p : ℕ×ℕ) := x*L-h<((p.1+p.2:ℕ):ℝ) ∧ ((p.1+p.2:ℕ):ℝ)≤x*L
  have point (p : ℕ×ℕ) : box (h/L) ((p.1+p.2:ℕ)/L) x=if test p then 1 else 0 := by
    rw [box_value]
    congr 1
    apply propext
    rw [←add_div,div_le_iff₀ pos,lt_div_iff₀ pos]
    dsimp only [test]
    constructor <;> intro v <;> constructor <;> linarith [v.1,v.2]
  simp only [point]
  rw [←Finset.sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast strip_pairs A (x*L) h

/-- The peak of the unnormalized box sum is controlled by the total
unordered deficit even when many representations have the same sum. -/
theorem raw_bound (A : Finset ℕ) (L : ℝ) (lp : 0<L) (h : ℕ) (x : ℝ) :
    (raw A L (h/L) ⋆ raw A L (h/L)) x ≤
      h/L*(2*((h:ℝ)+(((A.card+1).choose 2-(A+A).card:ℕ):ℝ))) := by
  let w := (h:ℝ)/L
  let C := 2*((h:ℝ)+(((A.card+1).choose 2-(A+A).card:ℕ):ℝ))
  rw [raw_convolution]
  calc
    _ ≤ ∫ t,box w 0 t*C := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => mul_nonneg (box_nonneg ..)
        (sum_nonneg (fun _ _ => box_nonneg ..)))) ((box_integrable w 0).mul_const C)
      exact Filter.Eventually.of_forall fun t => mul_le_mul_of_nonneg_left (strip_sum A L (x-t) lp h) (box_nonneg ..)
    _ = _ := by rw [integral_mul_const,integral_box _ _ (by dsimp [w];positivity)]

private theorem normalized_conv (f : ℝ→ℝ) (s x : ℝ) :
    ((fun t => s*f t) ⋆ (fun t => s*f t)) x=s^2*(f ⋆ f) x := by
  have conv (g : ℝ→ℝ) : (g ⋆ g) x=∫ t,g t*g (x-t) := by rw [convolution_def];rfl
  rw [conv,conv,←integral_const_mul]
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro t
  ring

set_option maxHeartbeats 1200000 in
/-- Smoothing an integer set by boxes of integer width `h` gives a
unit-interval density. Every essential-supremum lower bound in Green 35
therefore gives a finite inequality for every nonempty set in `[1,N]`. -/
theorem finite_transfer (A : Finset ℕ) (N h : ℕ) (hp : 0<h) (nonempty : A.Nonempty)
    (sub : A⊆Icc 1 N) :
    Green35.c ⊤ ≤ ENNReal.ofReal
      (2*((N:ℝ)+h)*((h:ℝ)+(((A.card+1).choose 2-(A+A).card:ℕ):ℝ))/(h*(A.card:ℝ)^2)) := by
  let L := (N:ℝ)+h
  let w := (h:ℝ)/L
  let s := ((A.card:ℝ)*w)⁻¹
  have hr : (0:ℝ)<h := by exact_mod_cast hp
  have lp : 0<L := by dsimp [L];positivity
  have wp : 0<w := div_pos hr lp
  have kp : (0:ℝ)<A.card := by exact_mod_cast card_pos.mpr nonempty
  have sp : 0<s := inv_pos.mpr (mul_pos kp wp)
  let f (t : ℝ) := s*raw A L w t
  have fn (t : ℝ) : 0≤f t := mul_nonneg sp.le (raw_nonneg ..)
  have density : Green35.IsUnitIntervalDensity f := by
    refine ⟨(raw_integrable A L w).const_mul s,fn,?_,?_⟩
    · intro t ht
      by_contra out
      have zero (a : ℕ) (ha : a∈A) : box w (a/L) t=0 := by
        rw [box_value,if_neg]
        rintro ⟨lo,hi⟩
        apply out
        have bound : (a:ℝ)≤N := by exact_mod_cast (mem_Icc.mp (sub ha)).2
        refine ⟨(by positivity : 0≤(a:ℝ)/L).trans lo,hi.le.trans ?_⟩
        dsimp only [w]
        rw [←add_div,div_le_one lp]
        dsimp only [L]
        linarith
      exact ht (by dsimp [f,raw];rw [sum_eq_zero zero,mul_zero])
    · dsimp only [f]
      rw [integral_const_mul,integral_raw _ _ _ wp.le]
      exact inv_mul_cancel₀ (mul_pos kp wp).ne'
  have cap (x : ℝ) : (f ⋆ f) x≤
      2*L*((h:ℝ)+(((A.card+1).choose 2-(A+A).card:ℕ):ℝ))/(h*(A.card:ℝ)^2) := by
    dsimp only [f]
    rw [normalized_conv]
    apply (mul_le_mul_of_nonneg_left (raw_bound A L lp h x) (sq_nonneg s)).trans_eq
    dsimp only [s,w]
    field_simp
  apply (sInf_le ⟨f,density,rfl⟩ : Green35.c ⊤≤eLpNorm (f ⋆ f) ⊤).trans
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  apply Filter.Eventually.of_forall
  intro x
  have pos : 0≤(f ⋆ f) x := by
    change 0≤∫ t,f t*f (x-t)
    exact integral_nonneg fun t => mul_nonneg (fn t) (fn _)
  simpa only [Real.norm_eq_abs,abs_of_nonneg pos] using cap x

#print axioms raw_bound
#print axioms finite_transfer
end Erdos840Green35
