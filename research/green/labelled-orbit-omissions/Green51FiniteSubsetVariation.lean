import Green51LabelledPoissonComparison

/-! # Total variation on labelled finite subsets from inclusion moments -/

open scoped Pointwise

open Finset Filter Green51BalancedOmissions
open scoped Topology Classical BigOperators

namespace Green51LabelledOmissions

variable {α X X' : Type*} [Fintype X] [Fintype X']

theorem moment_difference [DecidableEq α] (D : Finset α) (Y : X → Finset α) (Z : X' → Finset α)
    (subY : ∀ x,Y x⊆D) (subZ : ∀ x,Z x⊆D) (r : ℕ) :
    |orderMoment Y r-orderMoment Z r| ≤ orderDifference D r (inclusion Y) (inclusion Z) := by
  rw [orderMoment,orderMoment,subset_moment D Y subY,subset_moment D Z subZ,←sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

noncomputable def variation [Fintype α] (Y : X → Finset α) (Z : X' → Finset α) : ℝ :=
  univ.sup' univ_nonempty (fun A : Finset (Finset α) =>
    |event_mean (fun x => Y x∈A)-event_mean (fun x => Z x∈A)|)

theorem variation_attained [Fintype α] (Y : X → Finset α) (Z : X' → Finset α) :
    ∃ A : Finset (Finset α),variation Y Z =
      |event_mean (fun x => Y x∈A)-event_mean (fun x => Z x∈A)| := by
  obtain ⟨A,_,h⟩ := exists_mem_eq_sup' univ_nonempty (fun A : Finset (Finset α) =>
    |event_mean (fun x => Y x∈A)-event_mean (fun x => Z x∈A)|)
  exact ⟨A,h⟩

theorem variation_limit {α X X' : ℕ → Type*} [∀ i,Fintype (α i)] [∀ i,Fintype (X i)]
    [∀ i,Fintype (X' i)] (D : (i : ℕ) → Finset (α i)) (Y : (i : ℕ) → X i → Finset (α i))
    (Z : (i : ℕ) → X' i → Finset (α i)) (lam : ℝ)
    (subY : ∀ i x,Y i x ⊆ D i) (subZ : ∀ i x,Z i x ⊆ D i)
    (agree : ∀ r,Tendsto (fun i => orderDifference (D i) r (inclusion (Y i)) (inclusion (Z i)))
      atTop (𝓝 0))
    (momY : ∀ r,Tendsto (fun i => orderMoment (Y i) r) atTop (𝓝 (poissonFactor lam r))) :
    Tendsto (fun i => variation (Y i) (Z i)) atTop (𝓝 0) := by
  classical
  have momZ (r : ℕ) : Tendsto (fun i => orderMoment (Z i) r) atTop (𝓝 (poissonFactor lam r)) := by
    have h (i : ℕ) := abs_le.mp (moment_difference (D i) (Y i) (Z i) (subY i) (subZ i) r)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g:=fun i => orderMoment (Y i) r-orderDifference (D i) r (inclusion (Y i)) (inclusion (Z i)))
      (h:=fun i => orderMoment (Y i) r+orderDifference (D i) r (inclusion (Y i)) (inclusion (Z i)))
    · simpa only [sub_zero] using (momY r).sub (agree r)
    · simpa only [add_zero] using (momY r).add (agree r)
    · intro i
      linarith [(h i).2]
    · intro i
      linarith [(h i).1]
  choose A maxA using fun i => variation_attained (Y i) (Z i)
  simp_rw [maxA]
  exact labelled_event_limit D Y Z lam subY subZ agree momY momZ A

end Green51LabelledOmissions

#print axioms Green51LabelledOmissions.moment_difference
#print axioms Green51LabelledOmissions.variation
#print axioms Green51LabelledOmissions.variation_attained
#print axioms Green51LabelledOmissions.variation_limit
