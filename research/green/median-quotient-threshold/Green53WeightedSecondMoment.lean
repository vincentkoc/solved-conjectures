import Green53UniformFiniteSamples

/-! # Counting an empty family of trials by the centered second moment -/

open scoped Pointwise

open Finset
namespace Green53MedianQuotientThreshold
open scoped Classical

noncomputable def avg {Ω : Type*} [Fintype Ω] (f : Ω→ℝ) : ℝ := (∑ x,f x)/Fintype.card Ω

theorem avg_sum {Ω I : Type*} [Fintype Ω] [Fintype I] (f : I→Ω→ℝ) :
    avg (fun x => ∑ i,f i x)=∑ i,avg (f i) := by
  unfold avg; rw [sum_comm,sum_div]

theorem avg_add {Ω : Type*} [Fintype Ω] (f g : Ω→ℝ) :
    avg (fun x => f x+g x)=avg f+avg g := by simp [avg,sum_add_distrib,add_div]

theorem avg_mul {Ω : Type*} [Fintype Ω] (a : ℝ) (f : Ω→ℝ) :
    avg (fun x => a*f x)=a*avg f := by simp [avg,←mul_sum,mul_div_assoc]

theorem avg_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (a : ℝ) : avg (fun _ : Ω => a)=a := by
  simp [avg,Fintype.card_ne_zero]

theorem avg_indicator {Ω : Type*} [Fintype Ω] (P : Ω→Prop) :
    avg (fun x => if P x then (1:ℝ) else 0)=mass P := by
  unfold avg mass
  congr 1
  rw [←sum_filter]
  simp

theorem avg_mono {Ω : Type*} [Fintype Ω] {f g : Ω→ℝ} (bound : ∀ x,f x≤g x) : avg f≤avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => bound x)) (by positivity)

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.avg
#print axioms Green53MedianQuotientThreshold.avg_sum
#print axioms Green53MedianQuotientThreshold.avg_add
#print axioms Green53MedianQuotientThreshold.avg_mul
#print axioms Green53MedianQuotientThreshold.avg_const
#print axioms Green53MedianQuotientThreshold.avg_indicator
#print axioms Green53MedianQuotientThreshold.avg_mono
