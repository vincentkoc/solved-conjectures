import Green33BoundedDirectionMenus
import Green33CyclicProgressionCoordinates

/-! The finite bound for actual progressions with prescribed invertible steps.
Each direction has its own partition in the original cyclic coordinates. -/
open Finset
open scoped Classical
namespace Green33IntervalMenus
variable {N : ℕ} [NeZero N] {r : ℕ} {C : Fin r → Type*} [∀ i, DecidableEq (C i)]

noncomputable def unitOutputs (A : Finset (ZMod N)) (u : Fin r → (ZMod N)ˣ)
    (f : (i : Fin r) → ZMod N → C i) : Finset (ZMod N) :=
  univ.biUnion (fun i => progressionOutputs A (f i) (u i))

theorem unit_direction_budget (A : Finset (ZMod N)) (u : Fin r → (ZMod N)ˣ)
    (f : (i : Fin r) → ZMod N → C i) :
    2*menuBudget r*(unitOutputs A u f).card ≤ (menuBudget r-1)*A.card^2 := by
  let e (i : Fin r) := DistribMulAction.toAddEquiv (ZMod N) (u i)⁻¹
  have step (i : Fin r) : e i (u i)=1 := by
    change (↑((u i)⁻¹) : ZMod N)*(u i)=1
    exact Units.inv_mul _
  let g (i : Fin r) (z : ZMod N) := f i ((e i).symm z)
  have sub : unitOutputs A u f ⊆ menuOutputs A e g := by
    intro v hv
    obtain ⟨i,hi,inside⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨i,hi,covered_in_chart A (f i) (e i) (step i) inside⟩
  exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans (direction_menu_gap A e g)

theorem unit_direction_error (A : Finset (ZMod N)) (u : Fin r → (ZMod N)ˣ)
    (f : (i : Fin r) → ZMod N → C i) (B h : ℕ)
    (size : A.card^2≤2*N+B) (holes : N≤(unitOutputs A u f).card+h) :
    A.card^2≤ menuBudget r*(B+2*h) := by
  let D := menuBudget r
  have pos : 3≤D := Nat.le_max_left ..
  have gap := unit_direction_budget A u f
  change 2*D*_≤(D-1)*A.card^2 at gap
  have h₁ := Nat.mul_le_mul_left D size
  have h₂ := Nat.mul_le_mul_left (2*D) holes
  have eq : (D-1)+1=D := by omega
  change _≤D*_
  nlinarith only [gap,h₁,h₂,congrArg (fun x:ℕ => x*A.card^2) eq]

#print axioms unit_direction_budget
#print axioms unit_direction_error
end Green33IntervalMenus
