import Erdos722FreeCyclicCoordinates
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! Usable differences in a cyclic group. Short consecutive powers work
at every order, and every difference works when all prime divisors are large. -/
namespace Erdos722.CyclicPacking
open Finset
noncomputable section

theorem order_large_of_rough {N k : ℕ} [NeZero N]
    (rough : ∀ q : ℕ,q.Prime → q∣N → k<q) {d : ZMod N} (ne : d≠0) :
    k<addOrderOf d := by
  have nz : addOrderOf d≠1 := fun h => ne (AddMonoid.addOrderOf_eq_one_iff.mp h)
  have odd := Nat.minFac_prime nz
  have dv : addOrderOf d∣N := by simpa using (addOrderOf_dvd_card (x:=d))
  exact (rough _ odd ((Nat.minFac_dvd _).trans dv)).trans_le (Nat.minFac_le (addOrderOf_pos d))

theorem order_large_of_small {N k d : ℕ} (dp : 0<d) (small : k*d<N) :
    k<addOrderOf (d:ZMod N) := by
  rw [ZMod.addOrderOf_coe' N dp.ne']
  let g := N.gcd d
  have hg : g≤d := Nat.le_of_dvd dp (Nat.gcd_dvd_right N d)
  have eq : N/g*g=N := Nat.div_mul_cancel (Nat.gcd_dvd_left N d)
  by_contra! le
  have strict := (Nat.mul_le_mul_right g le).trans_lt ((Nat.mul_le_mul_left k hg).trans_lt small)
  exact strict.ne eq

theorem order_large_of_segment {N k m a b : ℕ} (ak : a≤m) (bk : b≤m) (ne : a≠b)
    (span : k*m<N) : k<addOrderOf ((a:ZMod N)-b) := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · have d := order_large_of_small (show 0<b-a by omega)
      ((Nat.mul_le_mul_left k (show b-a≤m by omega)).trans_lt span)
    rw [Nat.cast_sub lt.le] at d
    simpa only [←neg_sub (a:ZMod N) b,addOrderOf_neg] using d
  · have d := order_large_of_small (show 0<a-b by omega)
      ((Nat.mul_le_mul_left k (show a-b≤m by omega)).trans_lt span)
    simpa only [Nat.cast_sub gt.le] using d

#print axioms order_large_of_rough
#print axioms order_large_of_small
#print axioms order_large_of_segment
end
end Erdos722.CyclicPacking
