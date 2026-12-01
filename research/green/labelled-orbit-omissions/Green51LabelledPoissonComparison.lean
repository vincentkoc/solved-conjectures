import Green51LabelledCardinalityTails

/-! # Comparison of arbitrary events in sparse labelled random sets -/

open scoped Pointwise

open Finset Filter Green51BalancedOmissions
open scoped Topology Classical BigOperators

namespace Green51LabelledOmissions

variable {α X X' : Type*} [Fintype X] [Fintype X']

theorem all_size_difference (A : Finset (Finset α)) (B : ℕ) (Y : X → Finset α)
    (Z : X' → Finset α) (pos : 0<B) :
    |event_mean (fun x => Y x∈A)-event_mean (fun x => Z x∈A)| ≤
      (∑ b∈range B,|event_mean (fun x => Y x∈sizeLayer A b)-
        event_mean (fun x => Z x∈sizeLayer A b)|)+(orderMoment Y 1+orderMoment Z 1)/(B:ℝ) := by
  classical
  have h : |shortMass A B Y-shortMass A B Z| ≤
      ∑ b∈range B,|event_mean (fun x => Y x∈sizeLayer A b)-
        event_mean (fun x => Z x∈sizeLayer A b)| := by
    rw [shortMass,shortMass,←sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hY := short_error A B Y pos
  have hZ := short_error A B Z pos
  rw [abs_le] at h hY hZ ⊢
  rw [add_div]
  constructor <;> linarith

theorem labelled_event_limit {α X X' : ℕ → Type*} [∀ i,Fintype (X i)] [∀ i,Fintype (X' i)]
    (D : (i : ℕ) → Finset (α i)) (Y : (i : ℕ) → X i → Finset (α i))
    (Z : (i : ℕ) → X' i → Finset (α i)) (lam : ℝ)
    (subY : ∀ i x,Y i x ⊆ D i) (subZ : ∀ i x,Z i x ⊆ D i)
    (agree : ∀ r,Tendsto (fun i => orderDifference (D i) r (inclusion (Y i)) (inclusion (Z i)))
      atTop (𝓝 0))
    (momY : ∀ r,Tendsto (fun i => orderMoment (Y i) r) atTop (𝓝 (poissonFactor lam r)))
    (momZ : ∀ r,Tendsto (fun i => orderMoment (Z i) r) atTop (𝓝 (poissonFactor lam r)))
    (A : (i : ℕ) → Finset (Finset (α i))) :
    Tendsto (fun i => |event_mean (fun x => Y i x∈A i)-event_mean (fun x => Z i x∈A i)|)
      atTop (𝓝 0) := by
  classical
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun i => ha.trans_le (abs_nonneg _))
  · intro a ha
    obtain ⟨B,hB⟩ := exists_nat_gt (max ((poissonFactor lam 1+poissonFactor lam 1)/a) 0)
    have pos : (0:ℝ)<B := (le_max_right _ _).trans_lt hB
    have natpos : 0<B := by exact_mod_cast pos
    have small : (poissonFactor lam 1+poissonFactor lam 1)/(B:ℝ)<a := by
      apply (div_lt_iff₀ pos).mpr
      have aux := (div_lt_iff₀ ha).mp ((le_max_left _ _).trans_lt hB)
      linarith [mul_comm a (B:ℝ)]
    have low (b : ℕ) := labelled_layer_limit D Y Z lam subY subZ agree momY momZ b
      (fun i => sizeLayer (A i) b) (fun i => layer_size (A i) b)
    have head := tendsto_finsetSum (range B) (fun b _ => low b)
    simp only [sum_const_zero] at head
    have cap := head.add (((momY 1).add (momZ 1)).div_const (B:ℝ))
    rw [zero_add] at cap
    filter_upwards [cap.eventually_lt_const small] with i hi
    exact (all_size_difference (A i) B (Y i) (Z i) natpos).trans_lt hi

end Green51LabelledOmissions

#print axioms Green51LabelledOmissions.all_size_difference
#print axioms Green51LabelledOmissions.labelled_event_limit
