import FormalConjectures.Wikipedia.Buchi
import BuchiConicFourierMoment

/-! Reduction of an actual integer Büchi run to translated points on the modular conic. -/

set_option pp.fullNames true

open Finset
namespace Buchi.ConicWindow

theorem run_points {p M : ℕ} [Fact p.Prime] (odd : (2 : ZMod p) ≠ 0) {x a : ℤ}
    (run : ∀ n ∈ range M, IsSquare ((x+(n:ℤ))^2+a)) (nz : (a : ZMod p) ≠ 0) :
    ∀ n ∈ range M, ∃ u : (ZMod p)ˣ, (point (a : ZMod p) u).1 = (x : ZMod p) + n := by
  intro n hn
  obtain ⟨y,hy⟩ := run n hn
  have eq : (y : ZMod p)^2 = ((x : ZMod p) + n)^2 + (a : ZMod p) := by
    have rel := congrArg (Int.castRingHom (ZMod p)) (show y^2=(x+(n:ℤ))^2+a by rw [hy,pow_two])
    simpa using rel
  let z : conic (a : ZMod p) := ⟨((x : ZMod p) + n,(y : ZMod p)),eq⟩
  let e := pointsEquiv (a : ZMod p) nz odd
  exact ⟨e.symm z,congrArg (fun v : conic (a : ZMod p) => v.val.1) (e.apply_symm_apply z)⟩

#print axioms Buchi.ConicWindow.run_points

end Buchi.ConicWindow
