import Erdos478RationalStartNorm
import Erdos478RationalStartLift

/-! # Two-sided square-root bounds for every gap-two factorial collision -/
namespace Erdos478.RationalStarts
open PrimeSpacing
noncomputable section

/-- Every positive-denominator lift satisfies the lower bound, and for the same
index some lift attains the Dirichlet upper bound. -/
theorem gap_two_height_interval {p i : ℕ} (hp : p.Prime) (hit : Collision p i 2) :
    (∀ (a : ℤ) (b : ℕ), 0<b → (a:ZMod p)=(b:ZMod p)*i → p≤5*(max a.natAbs b)^2) ∧
    ∃ b : ℕ, 0<b ∧ ∃ a : ℤ, (a:ZMod p)=(b:ZMod p)*i ∧ max a.natAbs b≤p.sqrt :=
  ⟨fun a _ hb lift => quadratic_height hp hit a hb lift,square_lift p i hp.pos⟩

/-- The coefficient five is attained by a genuine positive-domain collision. -/
theorem coefficient_five_exact : Collision 5 1 2 ∧
    ((1:ℤ):ZMod 5)=(1:ZMod 5)*(1:ℕ) ∧ 5=5*(max (1:ℤ).natAbs (1:ℕ))^2 := by
  unfold Collision
  decide +kernel

theorem sixtyone_minimum : Collision 61 16 2 ∧ ((3:ℤ):ZMod 61)=(4:ZMod 61)*(16:ℕ) ∧
    ∀ (a : ℤ) (b : ℕ), 0<b → (a:ZMod 61)=(b:ZMod 61)*(16:ℕ) → 4≤max a.natAbs b := by
  have hit : Collision 61 16 2 := by unfold Collision;decide +kernel
  refine ⟨hit,by decide +kernel,?_⟩
  intro a b hb lift
  have low := quadratic_height (by decide : Nat.Prime 61) hit a hb lift
  by_contra! small
  have hi := Nat.pow_le_pow_left (by omega : max a.natAbs b≤3) 2
  omega

#print axioms gap_two_height_interval
#print axioms coefficient_five_exact
#print axioms sixtyone_minimum
end
end Erdos478.RationalStarts
