import CunninghamOffsetProducts

/-! Prime-power divisibility after shifting a multiplicative Cunningham coordinate. -/
namespace CunninghamChain.ShiftedDivisor
open Finset PairedFixedDivisor

theorem initial_units {q y j : ℕ} (pr : q.Prime) (yp : 0<y) (one : (y:ZMod q)=1)
    (small : j<orderOf (2:ZMod q)) (k : ℕ) :
    ¬q∣branch true j y ∧ ¬q∣branch false k y := by
  let : Fact q.Prime := ⟨pr⟩
  constructor
  · rw [←ZMod.natCast_eq_zero_iff]
    simp only [branch,if_true,Nat.cast_prod]
    apply prod_ne_zero_iff.mpr
    intro i hi
    rw [first_mod,one,show (1:ZMod q)+1=2 by norm_num,←pow_succ,sub_ne_zero]
    intro eq
    have dvd := orderOf_dvd_of_pow_eq_one eq
    have le := Nat.le_of_dvd (by omega : 0 < i + 1) dvd
    have := mem_range.mp hi
    omega
  · rw [←ZMod.natCast_eq_zero_iff]
    simp [branch,second_mod yp,one]

private theorem unit_mul_zero {R : Type*} [CommRing R] {a x : R} (u : IsUnit a) :
    a*x=0 ↔ x=0 := by
  simpa only [smul_eq_mul] using (u.smul_eq_zero (x:=x))

/-- The phase prefix and the constant lower coordinate are units at every lift.
This leaves precisely the active branch, even when the modulus has zero divisors. -/
theorem phase_transfer {q e j k x y : ℕ} (pr : q.Prime) (ep : 0<e) (xp : 0<x) (yp : 0<y)
    (one : (y:ZMod q)=1) (small : j<orderOf (2:ZMod q)) (b : Bool)
    (shift : coordinate (m:=q^e) b x=2^j*coordinate true y) :
    q^e∣branch b k x ↔ q^e∣prefixProduct (j+k) y := by
  obtain ⟨start,tail⟩ := initial_units pr yp one small (j+k)
  have us := (ZMod.isUnit_natCast_iff_not_dvd_pow pr ep).mpr start
  have ut := (ZMod.isUnit_natCast_iff_not_dvd_pow pr ep).mpr tail
  have us' : IsUnit (word j (coordinate (m:=q^e) true y)) := by
    simpa only [branch_mod yp,Bool.true_eq,if_true,one_mul] using us
  have sign : IsUnit (if b then 1 else (-1:ZMod (q^e))^k) := by
    cases b
    · exact (isUnit_one.neg).pow k
    · exact isUnit_one
  rw [←ZMod.natCast_eq_zero_iff,←ZMod.natCast_eq_zero_iff,←paired_zero]
  simp only [paired,Nat.add_zero,Nat.cast_mul]
  rw [mul_comm (branch true (j+k) y : ZMod (q^e)),unit_mul_zero ut,
    branch_mod xp,unit_mul_zero sign,branch_mod yp]
  simp only [if_true,one_mul,word_add,←shift,unit_mul_zero us']

#print axioms initial_units
#print axioms phase_transfer
end CunninghamChain.ShiftedDivisor
