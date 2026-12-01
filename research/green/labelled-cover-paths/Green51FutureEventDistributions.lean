import Green51UniformEmbeddingTransfer

/-! # Events of a finite random word with equal atom probabilities -/

open scoped Pointwise

open Finset Green51BalancedOmissions
open scoped Classical BigOperators

namespace Green51LabelledCoverPaths

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem point_decomposition (f : X → Y) (P : Y → Prop) :
    event_mean (fun x => P (f x)) = ∑ y : Y,(if P y then (1:ℝ) else 0)*event_mean (fun x => f x=y) := by
  classical
  have point (x : X) : (if P (f x) then (1:ℝ) else 0) =
      ∑ y : Y,(if P y then (1:ℝ) else 0)*(if f x=y then 1 else 0) := by
    have term (y : Y) : (if P y then (1:ℝ) else 0)*(if f x=y then 1 else 0) =
        if y=f x then (if P (f x) then 1 else 0) else 0 := by
      by_cases h : y=f x
      · subst y
        simp
      · simp [h,Ne.symm h]
    simp [term]
  unfold event_mean
  simp_rw [point]
  rw [finite_mean_sum]
  apply sum_congr rfl
  intro y _
  rw [finite_mean_mul]

theorem law_of_constant_fibres (f : X → Y)
    (fibres : ∀ y,event_mean (fun x => f x=y)=1/(Fintype.card Y:ℝ)) (P : Y → Prop) :
    event_mean (fun x => P (f x))=event_mean P := by
  classical
  rw [point_decomposition]
  simp_rw [fibres]
  simp only [←sum_mul,mul_one_div,event_mean,finite_mean,←sum_div]

theorem event_unit {X : Type*} [Fintype X] [Nonempty X] (P : X → Prop) :
    0≤event_mean P ∧ event_mean P≤1 := by
  classical
  constructor
  · rw [Green51SparseOrbitCounts.event_card]
    positivity
  · rw [←finite_mean_const (X:=X) 1]
    apply finite_mean_mono
    intro x
    by_cases h : P x <;> simp [h]

theorem product_mean {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    finite_mean (fun p : X×Y => f p.1 p.2)=finite_mean (fun x => finite_mean (f x)) := by
  classical
  simp only [finite_mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←sum_div,div_div]
  rw [mul_comm (Fintype.card Y:ℝ)]

end Green51LabelledCoverPaths

#print axioms Green51LabelledCoverPaths.point_decomposition
#print axioms Green51LabelledCoverPaths.law_of_constant_fibres
#print axioms Green51LabelledCoverPaths.event_unit
#print axioms Green51LabelledCoverPaths.product_mean
