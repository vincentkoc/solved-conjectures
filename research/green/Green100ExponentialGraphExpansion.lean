import Green100GraphDifferenceEnergy
import Green100EndomorphismErrors

/-! A cyclic enumeration whose successor is close to an additive
endomorphism has low graph energy. The same estimate forces sum and
difference expansion for every subset of its graph. -/

open Finset Green100DifferenceLabels Green100GraphDifferenceEnergy Green100ShiftAdditivityTests
  Green100EndomorphismErrors
open scoped Pointwise

namespace Green100ExponentialGraphExpansion

variable {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem graph_energy_test (hn : 1 < n) (f : ZMod n ≃ G) :
    (graph f).addEnergy (graph f) ≤ n*(failures (shift f)).card := by
  rw [energy]
  exact energy_test hn f

theorem graph_energy_defects (hn : 1 < n) (f : ZMod n ≃ G) (T : G →+ G) :
    (graph f).addEnergy (graph f) + 2*n*(errors (shift f) T).card^2 ≤
      3*(errors (shift f) T).card*n^2 := by
  have h := rejection_bound (shift f) T
  rw [← Fintype.card_congr f,ZMod.card] at h
  calc
    _ ≤ n*(failures (shift f)).card+2*n*(errors (shift f) T).card^2 := by
      gcongr
      exact graph_energy_test hn f
    _ = n*((failures (shift f)).card+2*(errors (shift f) T).card^2) := by ring
    _ ≤ n*(3*(errors (shift f) T).card*n) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem subset_expansion (hn : 1 < n) (f : ZMod n ≃ G) (A : Finset (ZMod n × G))
    (sub : A⊆graph f) :
    A.card^4 ≤ (A+A).card*(n*(failures (shift f)).card) ∧
    A.card^4 ≤ (A-A).card*(n*(failures (shift f)).card) := by
  have cap : A.addEnergy A ≤ n*(failures (shift f)).card :=
    (addEnergy_mono sub sub).trans (graph_energy_test hn f)
  have plus := le_card_add_mul_addEnergy A A
  have minus := le_card_add_mul_addEnergy A (-A)
  rw [card_neg,reflect_energy,←sub_eq_add_neg] at minus
  rw [show A.card^4=A.card^2*A.card^2 by ring]
  exact ⟨plus.trans (Nat.mul_le_mul_left _ cap),minus.trans (Nat.mul_le_mul_left _ cap)⟩

end Green100ExponentialGraphExpansion
