import Green51MarkedInclusionWeights

/-! # Mean inclusion bounds for tests of a labelled sample -/

open scoped Pointwise

open Finset Green51BalancedOmissions
open scoped Classical BigOperators

namespace Green51LabelledOmissions

variable {α X : Type*} [Fintype X]

noncomputable def inclusion (Y : X → Finset α) (R : Finset α) : ℝ :=
  event_mean (fun x => R ⊆ Y x)

noncomputable def lawPartial (D : Finset α) (A : Finset (Finset α)) (b k : ℕ)
    (mass : Finset α → ℝ) : ℝ :=
  ∑ j∈range (k+1),(-1:ℝ)^j*layerMass D A (b+j) mass

theorem average_layer (D : Finset α) (A : Finset (Finset α)) (r : ℕ) (Y : X → Finset α) :
    finite_mean (fun x => layerMass D A r (fun R => if R⊆Y x then 1 else 0)) =
      layerMass D A r (inclusion Y) := by
  classical
  unfold layerMass
  rw [finite_mean_sum]
  apply sum_congr rfl
  intro R _
  rw [finite_mean_mul]
  unfold inclusion event_mean
  congr 1
  apply congrArg finite_mean
  funext x
  by_cases h : R⊆Y x <;> simp [h]

theorem average_partial (D : Finset α) (A : Finset (Finset α)) (b k : ℕ) (Y : X → Finset α)
    (sub : ∀ x,Y x ⊆ D) (sizes : ∀ S∈A,S.card=b) :
    finite_mean (fun x => ∑ S∈A,markedPartial S (Y x) k)=lawPartial D A b k (inclusion Y) := by
  classical
  have eqv (x : X) : (∑ S∈A,markedPartial S (Y x) k) =
      ∑ j∈range (k+1),(-1:ℝ)^j*layerMass D A (b+j) (fun R => if R ⊆ Y x then 1 else 0) := by
    unfold markedPartial
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [←mul_sum,extension_layer A (Y x) D (sub x) b j sizes]
  simp_rw [eqv]
  rw [finite_mean_sum]
  apply sum_congr rfl
  intro j _
  rw [finite_mean_mul,average_layer]

theorem law_brackets (D : Finset α) (A : Finset (Finset α)) (b k : ℕ) (Y : X → Finset α)
    (sub : ∀ x,Y x⊆D) (sizes : ∀ S∈A,S.card=b) :
    lawPartial D A b (2*k+1) (inclusion Y) ≤ event_mean (fun x => Y x∈A) ∧
    event_mean (fun x => Y x∈A) ≤ lawPartial D A b (2*k) (inclusion Y) := by
  classical
  rw [←average_partial D A b _ Y sub sizes,←average_partial D A b _ Y sub sizes]
  constructor
  · apply finite_mean_mono
    intro x
    by_cases h : Y x∈A <;> simpa [h] using (layer_brackets A (Y x) k).1
  · apply finite_mean_mono
    intro x
    by_cases h : Y x∈A <;> simpa [h] using (layer_brackets A (Y x) k).2

theorem even_remainder (D : Finset α) (A : Finset (Finset α)) (b k : ℕ) (Y : X → Finset α)
    (sub : ∀ x,Y x⊆D) (sizes : ∀ S∈A,S.card=b) :
    |lawPartial D A b (2*k) (inclusion Y)-event_mean (fun x => Y x∈A)| ≤
      layerMass D A (b+(2*k+1)) (inclusion Y) := by
  classical
  obtain ⟨lo,hi⟩ := law_brackets D A b k Y sub sizes
  rw [abs_of_nonneg (sub_nonneg.mpr hi)]
  unfold lawPartial at lo ⊢
  rw [sum_range_succ,pow_succ,pow_mul] at lo
  norm_num at lo
  linarith

end Green51LabelledOmissions

#print axioms Green51LabelledOmissions.inclusion
#print axioms Green51LabelledOmissions.lawPartial
#print axioms Green51LabelledOmissions.average_layer
#print axioms Green51LabelledOmissions.average_partial
#print axioms Green51LabelledOmissions.law_brackets
#print axioms Green51LabelledOmissions.even_remainder
