import Erdos478ExceptionalFiberEnergies
import Erdos478InitialNewtonMoments
import Erdos478ArithmeticPairMass

/-! Match the scalar observations to samples of distinct factorial
residues and the ordered-pair budget to the actual factorial fibers. -/
namespace Erdos478.ProfileRecovery
open Finset FiberLogSurvival BirthdayBounds
open scoped Classical
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem elementary_sample (V : Finset α) (f : α → β) (k : ℕ) :
    elementary (V.image f) (fun y ↦ ((fiber V f y).card:ℝ)) k=((collisionFree V f k).card:ℝ) := by
  rw [free_sections V f (V.image f) (fun x hx ↦ mem_image_of_mem f hx)]
  simp only [elementary,Nat.cast_sum,Nat.cast_prod]

theorem energy_identity {γ : Type*} (S : Finset γ) (m : γ → ℕ) :
    profileEnergy S m+∑ x∈S,m x=∑ x∈S,(m x)^2 := by
  unfold profileEnergy
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases m x with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel];ring

theorem energy_from_two {γ δ : Type*} (S : Finset γ) (m : γ → ℕ) (T : Finset δ) (n : δ → ℕ)
    {r : ℕ} (two : 2≤r) (samples : ∀ k,k≤r → elementary S (fun x ↦ (m x:ℝ)) k=elementary T (fun x ↦ (n x:ℝ)) k) :
    profileEnergy S m=profileEnergy T n := by
  have mom := matching_power_moments S T _ _ samples
  have one := mom 1 (by decide) (by omega)
  simp only [pow_one] at one
  have sum_eq : (∑ x∈S,m x)=∑ x∈T,n x := by exact_mod_cast one
  have sq : (∑ x∈S,(m x)^2)=∑ x∈T,(n x)^2 := by exact_mod_cast mom 2 (by decide) two
  have a := energy_identity S m
  have b := energy_identity T n
  omega

omit [DecidableEq α] in
theorem pair_energy_eq (V : Finset α) (f : α → β) :
    profileEnergy (V.image f) (fun y ↦ (fiber V f y).card)=pairMass (V.image f) (excess V f) := by
  unfold profileEnergy pairMass
  apply sum_congr rfl
  intro y hy
  change (fiber V f y).card*((fiber V f y).card-1)=_
  rw [occupied_card V f hy]
  simp [mul_comm]

end Erdos478.ProfileRecovery

#print axioms Erdos478.ProfileRecovery.elementary_sample
#print axioms Erdos478.ProfileRecovery.energy_identity
#print axioms Erdos478.ProfileRecovery.energy_from_two
#print axioms Erdos478.ProfileRecovery.pair_energy_eq
