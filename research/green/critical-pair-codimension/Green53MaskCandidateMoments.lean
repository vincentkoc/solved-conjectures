import Green53AffineTrialVariance

/-! # A finite lower probability for the existence of a successful quotient -/

open scoped Pointwise

open Finset Green53MedianQuotientThreshold
namespace Green53CriticalPairCodimension
open scoped Classical

theorem trial_witness_mass {I Ω : Type*} [Fintype I] [Fintype Ω] [Nonempty Ω] (A : I→Ω→Prop) :
    (∑ i,mass (A i))^2≤ mass (fun x => ∃ i,A i x)*(∑ i,∑ j,mass (fun x => A i x ∧ A j x)) := by
  classical
  let B (i : I) (x : Ω) : ℝ := if A i x then 1 else 0
  let Y (x : Ω) := ∑ i,B i x
  let D (x : Ω) : ℝ := if ∃ i,A i x then 1 else 0
  have first : avg Y=∑ i,mass (A i) := by
    change avg (fun x => ∑ i,B i x)=_
    rw [avg_sum]
    simp [B,avg_indicator]
  have second : avg (fun x => Y x^2)=∑ i,∑ j,mass (fun x => A i x ∧ A j x) := by
    have expand (x : Ω) : Y x^2=∑ i,∑ j,B i x*B j x := by
      rw [sq,show Y x=∑ i,B i x from rfl,sum_mul]
      exact sum_congr rfl fun i _ => mul_sum ..
    simp_rw [expand]
    rw [avg_sum]
    apply sum_congr rfl
    intro i _
    rw [avg_sum]
    apply sum_congr rfl
    intro j _
    rw [←avg_indicator]
    apply congrArg avg
    funext x
    by_cases hi : A i x <;> by_cases hj : A j x <;> simp [B,hi,hj]
  have dmul (x : Ω) : D x*Y x=Y x := by
    by_cases h : ∃ i,A i x
    · simp [D,h]
    · push_neg at h; simp [Y,B,h]
  have dsq (x : Ω) : D x^2=D x := by by_cases h : ∃ i,A i x <;> simp [D,h]
  have cs := sum_mul_sq_le_sq_mul_sq (univ:Finset Ω) D Y
  simp_rw [dmul,dsq] at cs
  have massD : mass (fun x => ∃ i,A i x)=avg D := by
    symm
    convert avg_indicator (fun x => ∃ i,A i x) using 1
    apply congrArg avg
    funext x
    by_cases h : ∃ i,A i x <;> simp [D,h]
  rw [←first,←second,massD]
  unfold avg
  rw [div_pow,div_mul_div_comm,←sq]
  exact div_le_div_of_nonneg_right cs (sq_nonneg _)

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.trial_witness_mass
