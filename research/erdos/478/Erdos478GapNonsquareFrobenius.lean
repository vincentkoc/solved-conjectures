import Erdos478OddPrimeFrobeniusObstruction

/-! A nonsquare in the prime field whose square root appears in every gap
splitting field rules out an odd Frobenius period. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial Function
noncomputable section

theorem nonsquare_root_moves {q k : ℕ} [Fact q.Prime] (odd : Odd k)
    {R : Type*} [Field R] [CharP R q] (ι : ZMod q →+* R) {d : ZMod q}
    (ns : ¬ IsSquare d) {z : R} (root : z^2=ι d) :
    ¬ IsPeriodicPt (fun x : R => x^q) k z := by
  have moves : z^q≠z := by
    intro fixed
    obtain ⟨a,ha⟩ := (LocalWitness.pow_fixed_iff ι z).mp fixed
    apply ns
    refine ⟨a,ι.injective ?_⟩
    rw [map_mul,ha,←sq,root]
  have stable : (z^q)^2=z^2 := calc
    (z^q)^2 = (z^2)^q := by simp only [←pow_mul,Nat.mul_comm q 2]
    _ = z^2 := by rw [root,←map_pow,ZMod.pow_card]
  have neg := (sq_eq_sq_iff_eq_or_eq_neg.mp stable).resolve_left moves
  have orbit : IsPeriodicPt (fun x : R => x^q) 2 z := by
    change (z^q)^q=z
    calc
      (z^q)^q = (-z)^q := congrArg (fun x : R => x^q) neg
      _ = -(z^q) := map_neg (frobenius R q) z
      _ = z := by rw [neg,neg_neg]
  exact power_period_obstruction odd.coprime_two_left orbit moves

#print axioms nonsquare_root_moves
end
end Erdos478.PrimeLengthSieve
