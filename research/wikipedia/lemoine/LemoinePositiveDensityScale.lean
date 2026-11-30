import LemoineDyadicSecondMoment

/-! # Choosing a level which retains four powers of the logarithm -/

open Finset Filter Real
namespace Lemoine.RepresentationCounts

theorem sieve_scale {X : ℕ} (large : 2^32 ≤ X) :
    ∃ z : ℕ, 1<z ∧ z≤X/3 ∧ (z^8)^4≤X ∧ X<(z+1)^32 ∧
      log (2*(X:ℝ)) ≤ 33*log ((z:ℝ)+1) := by
  classical
  let P (z : ℕ) := z^32≤X
  let z := Nat.findGreatest P X
  have two : 2≤X := (by decide : 2≤2^32).trans large
  have lower : 2 ≤ z := Nat.le_findGreatest (P:=P) two large
  have low : z^32 ≤ X := Nat.findGreatest_spec (P:=P) two large
  have next : X<(z+1)^32 := by
    apply lt_of_not_ge
    intro h
    have zz : z+1 ≤ X := (Nat.le_self_pow (by decide : 32≠0) _).trans h
    exact Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self _) zz h
  have six : 3*z ≤ z^32 := by
    have sq : 3≤z^2 := (by decide : 3≤2^2).trans (Nat.pow_le_pow_left lower _)
    calc
      _ ≤ z^2*z := Nat.mul_le_mul_right _ sq
      _ = z^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have zpos : (0:ℝ) < z+1 := by positivity
  have cut : z ≤ X/3 := (Nat.le_div_iff_mul_le (by decide)).mpr ((Nat.mul_comm z 3) ▸ six.trans low)
  have upper : 2*X ≤ (z+1)^33 := by
    calc
      _ ≤ (z+1)*(z+1)^32 := Nat.mul_le_mul (by omega) next.le
      _ = _ := by ring
  have logs := log_le_log (by positivity : 0 < ((2*X:ℕ):ℝ))
    (show ((2*X:ℕ):ℝ) ≤ ((z+1:ℕ):ℝ)^33 by exact_mod_cast upper)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,log_pow] at logs
  exact ⟨z,lower,cut,by simpa only [←pow_mul] using low,next,by simpa using logs⟩

end Lemoine.RepresentationCounts

#print axioms Lemoine.RepresentationCounts.sieve_scale
