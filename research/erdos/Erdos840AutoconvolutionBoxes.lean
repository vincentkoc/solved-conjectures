import Mathlib

/-! Convolving a sum of equally wide interval indicators and translating the integration variable. -/
namespace Erdos840Green35
open MeasureTheory Finset
open scoped Convolution

/-- Indicator of a real interval with lower endpoint `a` and width `w`. -/
noncomputable def box (w a : ℝ) : ℝ→ℝ := (Set.Ico a (a+w)).indicator (fun _ => 1)

theorem box_value (w a t : ℝ) : box w a t=if a≤t ∧ t<a+w then 1 else 0 := by
  classical
  simp [box,Set.indicator_apply,Set.mem_Ico]

theorem box_nonneg (w a t : ℝ) : 0≤box w a t := by rw [box_value];split <;> norm_num

theorem integral_box (w a : ℝ) (hw : 0≤w) : ∫ t,box w a t=w := by
  rw [box,integral_indicator_const _ measurableSet_Ico,smul_eq_mul,mul_one,measureReal_def,
    Real.volume_Ico,ENNReal.toReal_ofReal (by linarith : 0≤a+w-a)]
  ring

theorem box_integrable (w a : ℝ) : Integrable (box w a) := by
  exact (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (hs:=measure_Ico_lt_top.ne))

private theorem pair_integrable (w a b x : ℝ) :
    Integrable (fun t => box w a t*box w b (x-t)) := by
  apply (box_integrable w a).mul_bdd (c:=1)
  · exact (((measurable_const.indicator measurableSet_Ico).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg (box_nonneg ..),box_value]
    split <;> norm_num

private theorem shift_pair (w a b x : ℝ) :
    (∫ t,box w a t*box w b (x-t))=∫ t,box w 0 t*box w (a+b) (x-t) := by
  rw [←integral_add_right_eq_self (fun t => box w a t*box w b (x-t)) a]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  simp only [box_value]
  congr 1 <;> congr 1 <;> congr 1 <;> apply propext <;> constructor <;> intro h <;> linarith

/-- Superposition of intervals at the scaled labels. -/
noncomputable def raw (A : Finset ℕ) (L w t : ℝ) := ∑ a∈A,box w (a/L) t

theorem raw_nonneg (A : Finset ℕ) (L w t : ℝ) : 0≤raw A L w t :=
  sum_nonneg fun _ _ => box_nonneg ..

theorem raw_integrable (A : Finset ℕ) (L w : ℝ) : Integrable (raw A L w) :=
  integrable_finsetSum _ (fun _ _ => box_integrable ..)

theorem integral_raw (A : Finset ℕ) (L w : ℝ) (hw : 0≤w) :
    (∫ t,raw A L w t)=A.card*w := by
  unfold raw
  rw [integral_finsetSum]
  · simp [integral_box w _ hw]
  · exact fun _ _ => box_integrable ..

/-- Centering the first interval converts the self-convolution into a
moving count of ordered sums against a single interval in the input. -/
theorem raw_convolution (A : Finset ℕ) (L w x : ℝ) :
    (raw A L w ⋆ raw A L w) x =
      ∫ t,box w 0 t*(∑ p∈A×ˢA,box w ((p.1+p.2:ℕ)/L) (x-t)) := by
  have conv : (raw A L w ⋆ raw A L w) x=∫ t,raw A L w t*raw A L w (x-t) := by
    rw [convolution_def];rfl
  rw [conv]
  have expand (t : ℝ) : raw A L w t*raw A L w (x-t)=
      ∑ p∈A×ˢA,box w (p.1/L) t*box w (p.2/L) (x-t) := by
    simp [raw,sum_product,sum_mul_sum]
  simp_rw [expand,Finset.mul_sum]
  rw [integral_finsetSum _ (fun p _ => pair_integrable w (p.1/L) (p.2/L) x),
    integral_finsetSum _ (fun p _ => pair_integrable w 0 (((p.1+p.2:ℕ):ℝ)/L) x)]
  apply sum_congr rfl
  intro p _
  simpa only [Nat.cast_add,add_div] using shift_pair w (p.1/L) (p.2/L) x

#print axioms box
#print axioms box_value
#print axioms box_nonneg
#print axioms box_integrable
#print axioms integral_box
#print axioms raw
#print axioms raw_nonneg
#print axioms raw_integrable
#print axioms integral_raw
#print axioms raw_convolution
end Erdos840Green35
