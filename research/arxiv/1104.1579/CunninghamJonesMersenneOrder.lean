import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! The exponent of two modulo its Mersenne number is exact,
including the one-element residue ring at the first index. -/
namespace CunninghamChain.JonesFactorCounting.TameFields

theorem order_two_mersenne {h : ℕ} (hp : 0<h) : orderOf (2:ZMod (2^h-1))=h := by
  let e := 2^h-1
  have pos : 0<2^h := by positivity
  apply (orderOf_eq_iff hp).mpr
  constructor
  · have identity : 2^h=e+1 := by dsimp [e];omega
    change (2:ZMod e)^h=1
    calc (2:ZMod e)^h = ((2^h:ℕ):ZMod e) := by push_cast;rfl
         _ = 1 := by rw [identity,Nat.cast_add,Nat.cast_one,ZMod.natCast_self,zero_add]
  · intro j jh jp eq
    have low : 1<2^j := one_lt_pow₀ (by decide) jp.ne'
    have growth : 2^(j+1)≤2^h := Nat.pow_le_pow_right (by decide) jh
    rw [pow_succ] at growth
    have upper : 2^j<e := by dsimp [e];omega
    have em : 1<e := by omega
    have cast : ((2^j:ℕ):ZMod e)=(1:ℕ) := by simpa [e] using eq
    have md := (ZMod.natCast_eq_natCast_iff' _ _ _).mp cast
    rw [Nat.mod_eq_of_lt upper,Nat.mod_eq_of_lt em] at md
    omega

#print axioms order_two_mersenne
end CunninghamChain.JonesFactorCounting.TameFields
