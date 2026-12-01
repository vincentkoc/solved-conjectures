import Erdos722PrimePowerOptionCounts
import Erdos722AnchorCompatibility

/-! The fourteen fourth points in a framed 17-point projective line have
two different relative degrees. -/
namespace Erdos722.SublineInterpolation
open Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem binary_frame_degrees (sk : Fintype.card K=16) :
    Module.finrank (Subfield.closure (∅ : Set K)) K=4 ∧
    (unusedOfDegree (∅ : Set K) 2).card=2 ∧ (unusedOfDegree (∅ : Set K) 4).card=12 ∧
    (unusedOfDegree (∅ : Set K) 1).card=0 := by
  classical
  let A := (∅ : Set K)
  have bot : Nat.card (Subfield.closure A)=2 := by rw [show A=∅ from rfl,Subfield.closure_empty,Subfield.card_bot K 2]
  have order := Module.natCard_eq_pow_finrank (K:=Subfield.closure A) (V:=K)
  rw [bot,Nat.card_eq_fintype_card,sk] at order
  have rk : Module.finrank (Subfield.closure A) K=4 := Nat.pow_right_injective (by decide : 1<2) order.symm
  have d2 : 2^(0+1)∣Module.finrank (Subfield.closure A) K := by rw [rk]; decide
  have d4 : 2^(1+1)∣Module.finrank (Subfield.closure A) K := by rw [rk]; decide
  have two := prime_power_option_count A Nat.prime_two 0 d2
  have four := prime_power_option_count A Nat.prime_two 1 d4
  rw [bot] at two four
  have used : usedCoordinates A={0,1} := by
    ext x
    simp [usedCoordinates,A]
  have ones := unassigned_rigid_count A
  rw [used,card_pair zero_ne_one,bot] at ones
  exact ⟨rk,two,four,ones⟩

#print axioms binary_frame_degrees
end Erdos722.SublineInterpolation
