import Erdos478SignedInversionSlots

/-! # Counting pairs of signed inversion types -/
namespace Erdos478.SignedProducts

open Finset

variable {A : Type*} [Fintype A]

def population (k : A → Kind) (i : Kind) := (univ.filter fun x => k x = i).card

private theorem sum_by_kind (k : A → Kind) (f : Kind → ℕ) :
    ∑ x : A, f (k x) = ∑ i : Kind, population k i * f i := by
  classical
  rw [← sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=k) (fun _ _ => mem_univ _) (fun x => f (k x))]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ _x ∈ univ.filter (fun x => k x = i), f i := by
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ = _ := by simp [population]

private theorem sum_over_types (g : Kind → ℕ) : ∑ i : Kind, g i =
    g .empty + g .even + g .odd + g .mixed + g .full := by
  rw [show (univ : Finset Kind) = {.empty,.even,.odd,.mixed,.full} by decide]
  simp [add_assoc]

theorem weight_population (k : A → Kind) : ∑ x : A, weight (k x) =
    2*population k .even + 2*population k .odd +
    3*population k .mixed + 4*population k .full := by
  rw [sum_by_kind,sum_over_types]
  simp [weight,mul_comm]

theorem pair_capacity (k : A → Kind) :
    let e := population k .even
    let o := population k .odd
    let m := population k .mixed
    let f := population k .full
    ∑ x : A, ∑ y : A, capacity (k x) (k y) =
      2*(4*e*o+4*m*(e+o)+8*f*(e+o)+3*m^2+8*m*f+4*f^2) := by
  dsimp only
  calc
    _ = ∑ i : Kind, population k i * ∑ j : Kind, population k j * capacity i j := by
      simp_rw [← sum_by_kind]
    _ = _ := by
      simp_rw [sum_over_types]
      simp only [capacity]
      ring

#print axioms weight_population
#print axioms pair_capacity
end Erdos478.SignedProducts
