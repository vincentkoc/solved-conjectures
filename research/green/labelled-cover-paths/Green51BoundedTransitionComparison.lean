import Green51CriticalSurvivorRank
import Green51FutureEventDistributions

/-! # Finite total variation for a bounded transition probability -/

open scoped Pointwise

open Finset Green51BalancedOmissions Green51LabelledOmissions
open scoped Classical BigOperators

namespace Green51LabelledCoverPaths

theorem weighted_atoms {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y) (g : Y → ℝ) :
    finite_mean (fun x => g (f x)) = ∑ y : Y,g y*event_mean (fun x => f x=y) := by
  classical
  have point (x : X) : g (f x)=∑ y : Y,g y*(if f x=y then 1 else 0) := by
    symm
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro b _ h
      simp [Ne.symm h]
    · simp
  calc
    _ = finite_mean (fun x => ∑ y : Y,g y*(if f x=y then 1 else 0)) :=
      congrArg finite_mean (funext point)
    _ = _ := by rw [finite_mean_sum];simp only [finite_mean_mul,event_mean]

theorem weighted_upper {X X' Y : Type*} [Fintype X] [Fintype X'] [Fintype Y]
    (f : X → Y) (h : X' → Y) (g : Y → ℝ) (unit : ∀ y,0≤g y ∧ g y≤1)
    {c : ℝ} (dom : ∀ P : Y → Prop,event_mean (fun x => P (f x))-event_mean (fun x => P (h x))≤c) :
    finite_mean (fun x => g (f x))-finite_mean (fun x => g (h x))≤c := by
  classical
  let D := fun y => event_mean (fun x => f x=y)-event_mean (fun x => h x=y)
  let P := fun y => 0≤D y
  have bound := dom P
  rw [point_decomposition f P,point_decomposition h P,←sum_sub_distrib] at bound
  rw [weighted_atoms f g,weighted_atoms h g,←sum_sub_distrib]
  refine le_trans (sum_le_sum (fun y _ => ?_)) bound
  rw [←mul_sub,←mul_sub]
  change g y*D y ≤ (if P y then 1 else 0)*D y
  by_cases pos : P y
  · rw [if_pos pos,one_mul]
    exact mul_le_of_le_one_left pos (unit y).2
  · rw [if_neg pos,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (unit y).1 (le_of_not_ge pos)

theorem kernel_contract {α X X' : Type*} [Fintype α] [Fintype X] [Fintype X']
    (Y : X → Finset α) (Z : X' → Finset α) (g : Finset α → ℝ) (unit : ∀ S,0≤g S ∧ g S≤1) :
    |finite_mean (fun x => g (Y x))-finite_mean (fun x => g (Z x))| ≤ variation Y Z := by
  apply abs_le.mpr
  constructor
  · have h := weighted_upper Z Y g unit (c:=variation Y Z) (fun P => by
      have t := (abs_le.mp (predicate_variation Y Z P)).1
      linarith)
    linarith
  · exact weighted_upper Y Z g unit (fun P => (abs_le.mp (predicate_variation Y Z P)).2)

theorem bad_event_error {X : Type*} [Fintype X] (P : X → Prop) (f g : X → ℝ)
    (uf : ∀ x,0≤f x ∧ f x≤1) (ug : ∀ x,0≤g x ∧ g x≤1) (agree : ∀ x,¬P x → f x=g x) :
    |finite_mean f-finite_mean g| ≤ event_mean P := by
  classical
  have one_side (u v : X → ℝ) (uu : ∀ x,0≤u x ∧ u x≤1) (uv : ∀ x,0≤v x ∧ v x≤1)
      (eq : ∀ x,¬P x → u x=v x) : finite_mean u-finite_mean v≤event_mean P := by
    rw [mean_subtract]
    apply finite_mean_mono
    intro x
    by_cases h : P x
    · rw [if_pos h]
      linarith [(uu x).2,(uv x).1]
    · rw [if_neg h,eq x h,sub_self]
  exact abs_le.mpr ⟨by have h := one_side g f ug uf (fun x h => (agree x h).symm);linarith,
    one_side f g uf ug agree⟩

end Green51LabelledCoverPaths

#print axioms Green51LabelledCoverPaths.weighted_atoms
#print axioms Green51LabelledCoverPaths.weighted_upper
#print axioms Green51LabelledCoverPaths.kernel_contract
#print axioms Green51LabelledCoverPaths.bad_event_error
