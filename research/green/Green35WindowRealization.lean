import Green35WindowProfile
import FormalConjectures.GreensOpenProblems.«35»
import FormalConjectures.OptimizationConstants.«1a»

/-! Constructing continuous test functions from the Cloninger–Steinerberger bin masses. -/
namespace Green35Window
open MeasureTheory Finset Erdos840Green35
open scoped Convolution ENNReal

private theorem boxes_zero {n h : ℕ} {p : Fin n → ℝ} {L d t : ℝ} (hL : 0 < L)
    (hd : ((n:ℝ)-1+h)/L ≤ d) (out : t ∉ Set.Icc 0 d) :
    boxes p (fun i => (i.val:ℝ)/L) ((h:ℝ)/L) t = 0 := by
  unfold boxes
  apply sum_eq_zero
  intro i _
  rw [box_value,if_neg,mul_zero]
  rintro ⟨lo,hi⟩
  apply out
  have imax : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  refine ⟨(by positivity : 0 ≤ (i.val:ℝ)/L).trans lo, hi.le.trans (?_ : _ ≤ d)⟩
  rw [← add_div]
  exact (div_le_div_of_nonneg_right (by linarith) hL.le).trans hd

private theorem norm_convolution (f : ℝ → ℝ) (r x : ℝ) :
    ((fun t => r * f t) ⋆ (fun t => r * f t)) x = r^2*(f ⋆ f) x := by
  change (∫ t, (r * f t) * (r * f (x-t))) = r^2 * ∫ t, f t * f (x-t)
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)

private theorem shift_convolution (f : ℝ → ℝ) (r x : ℝ) :
    (∫ t, f (x-t+r) * f (t+r)) = (f ⋆ f) (x+2*r) := by
  change _ = ∫ t, f t * f (x+2*r-t)
  rw [← integral_add_right_eq_self (fun t => f t * f (x+2*r-t)) r]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by
    dsimp only
    rw [show x+2*r-(t+r)=x-t+r by ring,mul_comm])

/-- Relative loss of smoothing an `n`-bin vector with a box `h` cells wide. -/
noncomputable def loss (n h : ℕ) : ℝ := ((n:ℝ)-1+h)*(h+1)/(n*h)

/-- A finite window certificate constructs a genuine Green 35 test density. -/
theorem green_le_window {n h : ℕ} (hn : 0 < n) (hh : 0 < h)
    {p : Fin n → ℝ} (hp : IsProfile p) {M : ℝ} (hm : WindowCap p M) :
    Green35.c ⊤ ≤ ENNReal.ofReal (loss n h * M) := by
  let L := (n:ℝ)-1+h
  let w := (h:ℝ)/L
  let a (i : Fin n) := (i.val:ℝ)/L
  let f := boxes p a w
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr : (0:ℝ) < h := by exact_mod_cast hh
  have hL : 0 < L := by dsimp [L];linarith
  have hw : 0 < w := div_pos hr hL
  have pos (x : ℝ) := boxes_nonneg hp.1 a w x
  have density : Green35.IsUnitIntervalDensity (fun t => w⁻¹ * f t) := by
    refine ⟨(boxes_integrable p a w).const_mul _,fun x => mul_nonneg (inv_nonneg.mpr hw.le) (pos x),?_,?_⟩
    · intro t ht
      by_contra out
      have z : f t = 0 := boxes_zero hL (by change L/L ≤ 1; rw [div_self hL.ne']) out
      exact ht (by change w⁻¹ * f t = 0; rw [z,mul_zero])
    · dsimp only [f]
      rw [integral_const_mul,integral_boxes p a w hw.le,hp.2,one_mul,inv_mul_cancel₀ hw.ne']
  apply (sInf_le ⟨_,density,rfl⟩ : Green35.c ⊤ ≤ _).trans
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,norm_convolution,abs_of_nonneg]
  · have bound := window_convolution p hp hm hn h hL x
    apply (mul_le_mul_of_nonneg_left bound (sq_nonneg w⁻¹)).trans_eq
    dsimp only [w,L,loss]
    field_simp
  · apply mul_nonneg (sq_nonneg _)
    change 0 ≤ ∫ t, f t * f (x-t)
    exact integral_nonneg fun t => mul_nonneg (pos t) (pos _)

/-- The coefficients admissible in the literal optimization-constant definition. -/
def halfCoefficients : Set ℝ := {C : ℝ | ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 →
    C * (∫ x in (-1/4 : ℝ)..(1/4), f x)^2 ≤
      sSup {∫ x, f (t-x) * f x | t ∈ Set.Icc (-1/2 : ℝ) (1/2)}}

/-- Each admissible half-length coefficient obeys the bound from a test profile. -/
theorem half_coefficient_le {n h : ℕ} (hn : 0 < n) (hh : 0 < h)
    {p : Fin n → ℝ} (hp : IsProfile p) {M : ℝ} (hm : WindowCap p M)
    {C : ℝ} (hC : C ∈ halfCoefficients) : C ≤ 2 * loss n h * M := by
  let L := 2*((n:ℝ)-1+h)
  let w := (h:ℝ)/L
  let a (i : Fin n) := (i.val:ℝ)/L
  let f := boxes p a w
  let g (x : ℝ) := f (x+1/4)
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr : (0:ℝ) < h := by exact_mod_cast hh
  have hL : 0 < L := by dsimp [L];linarith
  have hw : 0 < w := div_pos hr hL
  have pos : 0 ≤ g := fun t => boxes_nonneg hp.1 ..
  have gm : MemLp g 2 := (boxes_memLp p a w).comp_measurePreserving
    (measurePreserving_add_right volume (1/4:ℝ))
  have mass : (∫ x in (-1/4:ℝ)..(1/4), g x) = w := by
    rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · change (∫ x, f (x+1/4)) = _
      rw [integral_add_right_eq_self,integral_boxes p a w hw.le,hp.2,one_mul]
    · intro x out
      apply boxes_zero (d := 1/2) hL
      · rw [div_le_iff₀ hL]; dsimp [L]; linarith
      · rintro ⟨lo,hi⟩; exact out ⟨by linarith,by linarith⟩
  let peaks := {v : ℝ | ∃ t ∈ Set.Icc (-1/2:ℝ) (1/2), (∫ x, g (t-x) * g x) = v}
  have upper : sSup peaks ≤ w*((h+1:ℝ)*M/n) := by
    apply csSup_le (show peaks.Nonempty from ⟨_,0,by norm_num,rfl⟩)
    rintro _ ⟨t,_,rfl⟩
    dsimp only [g]
    rw [shift_convolution]
    exact window_convolution p hp hm hn h hL _
  have bound := hC pos gm
  rw [mass] at bound
  have cap : C*w^2 ≤ w*((h+1:ℝ)*M/n) := bound.trans upper
  apply ((le_div_iff₀ (sq_pos_of_pos hw)).mpr cap).trans_eq
  dsimp only [w,L,loss]
  field_simp

/-- The same certificate bounds the actual pointwise supremum in optimization problem 1a. -/
theorem half_le_window {n h : ℕ} (hn : 0 < n) (hh : 0 < h)
    {p : Fin n → ℝ} (hp : IsProfile p) {M : ℝ} (hM : 0 ≤ M) (hm : WindowCap p M) :
    Constant1a.C1a ≤ 2 * loss n h * M := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply Real.sSup_le
  · exact fun _ => half_coefficient_le hn hh hp hm
  · dsimp only [loss]
    apply mul_nonneg _ hM
    exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))

#print axioms loss
#print axioms green_le_window
#print axioms halfCoefficients
#print axioms half_coefficient_le
#print axioms half_le_window
end Green35Window
