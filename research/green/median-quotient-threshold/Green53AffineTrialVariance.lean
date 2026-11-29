import Green53WeightedSecondMoment

/-! # Exact second moments for potentially empty families of successful trials -/

open scoped Pointwise

open Finset
namespace Green53MedianQuotientThreshold
open scoped Classical
variable {I Ω : Type*} [Fintype I] [Fintype Ω] [Nonempty Ω]

theorem empty_variance (A : I→Ω→Prop) (p : ℝ) (same : ∀ i,mass (A i)=p) :
    mass (fun x => ∀ i,¬A i x)*((Fintype.card I:ℝ)*p)^2 ≤
      (∑ i,∑ j,mass (fun x => A i x ∧ A j x))-((Fintype.card I:ℝ)*p)^2 := by
  classical
  let B (i : I) (x : Ω) : ℝ := if A i x then 1 else 0
  let Y (x : Ω) := ∑ i,B i x
  let m := (Fintype.card I:ℝ)*p
  have first : avg Y=m := by
    change avg (fun x => ∑ i,B i x)=_
    rw [avg_sum]
    simp [B,avg_indicator,same,m]
  have expand : ∀ x,Y x^2=∑ i,∑ j,B i x*B j x := by
    intro x
    rw [sq,show Y x=∑ i,B i x from rfl,sum_mul]
    exact sum_congr rfl fun i _ => mul_sum ..
  have second : avg (fun x => Y x^2)=∑ i,∑ j,mass (fun x => A i x ∧ A j x) := by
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
  have centered : avg (fun x => (Y x-m)^2)=avg (fun x => Y x^2)-m^2 := by
    have id (x : Ω) : (Y x-m)^2=Y x^2+((-2*m)*Y x+m^2) := by ring
    simp_rw [id]
    rw [avg_add,avg_add,avg_mul,avg_const,first]
    ring
  have point (x : Ω) : m^2*(if ∀ i,¬A i x then 1 else 0)≤(Y x-m)^2 := by
    by_cases none : ∀ i,¬A i x
    · simp [none,Y,B]
    · simp [none,sq_nonneg]
  have h := avg_mono point
  have indicator : avg (fun x => if ∀ i,¬A i x then (1:ℝ) else 0)=mass (fun x => ∀ i,¬A i x) := by
    convert avg_indicator (fun x => ∀ i,¬A i x) using 1
    congr 1
    funext x
    by_cases e : ∀ i,¬A i x <;> simp [e]
  rw [avg_mul,indicator,centered,second] at h
  simpa [m,mul_comm] using h

theorem dependent_pairs (A : I→Ω→Prop) (p : ℝ) (same : ∀ i,mass (A i)=p)
    (dep : I→I→Prop) (ind : ∀ i j,¬dep i j → mass (fun x => A i x ∧ A j x)=p^2) :
    mass (fun x => ∀ i,¬A i x)*((Fintype.card I:ℝ)*p)^2 ≤
      ∑ i,∑ j,if dep i j then mass (fun x => A i x ∧ A j x) else 0 := by
  classical
  have one (i j) : mass (fun x => A i x ∧ A j x)≤p^2+
      (if dep i j then mass (fun x => A i x ∧ A j x) else 0) := by
    split_ifs with h
    · linarith [sq_nonneg p]
    · simp [ind i j h]
  have h := sum_le_sum (s:=(univ:Finset I)) (fun i _ =>
    sum_le_sum (s:=(univ:Finset I)) (fun j _ => one i j))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  have v := empty_variance A p same
  nlinarith

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.empty_variance
#print axioms Green53MedianQuotientThreshold.dependent_pairs
