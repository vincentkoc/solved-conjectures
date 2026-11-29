import Green51FiniteIncidenceMoments

/-! # Total mass and event probabilities of finite set valued observations -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51BalancedOmissions

noncomputable def configuration_mass {X ι : Type*} [Fintype X] (D : X → Finset ι) (S : Finset ι) : ℝ :=
  event_mean (fun x => D x=S)

theorem configuration_nonneg {X ι : Type*} [Fintype X] (D : X → Finset ι) (S : Finset ι) :
    0 ≤ configuration_mass D S := by
  unfold configuration_mass event_mean finite_mean
  positivity

theorem configuration_event {X ι : Type*} [Fintype X] (D : X → Finset ι) (E : Finset (Finset ι)) :
    ∑ S∈E,configuration_mass D S=event_mean (fun x => D x∈E) := by
  classical
  unfold configuration_mass event_mean
  rw [←finite_mean_sum]
  congr 1
  funext x
  calc
    _ = ∑ S∈E,@ite ℝ (D x=S) ((D x).decidableEq S) 1 0 := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases h : D x=S <;> simp [h]
    _ = _ := by
      rw [Finset.sum_ite_eq E (D x) (fun _ => (1:ℝ))]
      by_cases h : D x∈E <;> simp [h]

theorem configuration_total {X ι : Type*} [Fintype X] [Nonempty X] (U : Finset ι)
    (D : X → Finset ι) (sub : ∀ x,D x⊆U) : ∑ S∈U.powerset,configuration_mass D S=1 := by
  rw [configuration_event]
  unfold event_mean
  simpa [mem_powerset.mpr (sub _)] using (finite_mean_const (X:=X) 1)

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.configuration_mass
#print axioms Green51BalancedOmissions.configuration_nonneg
#print axioms Green51BalancedOmissions.configuration_event
#print axioms Green51BalancedOmissions.configuration_total
