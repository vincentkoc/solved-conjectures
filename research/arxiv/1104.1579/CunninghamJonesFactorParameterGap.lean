import CunninghamJonesDyadicFactorLifts

/-! Equal small factor constants force multiplicative separation of Jones parameters. -/
namespace CunninghamChain.JonesFactorCounting

theorem same_small_constant {a b : ℤ} {t u e : ℕ} (tu : t≤u)
    (room : u+2<2*(t-e)) (ha : a.natAbs^2≤2^t) (hb : b.natAbs^2≤2^u)
    (lift : (2:ℤ)^(t-e)∣a-b) : a=b := by
  by_contra neq
  have pos := Int.natAbs_pos.mpr (sub_ne_zero.mpr neq)
  have dv := Int.natAbs_dvd_natAbs.mpr lift
  rw [Int.natAbs_pow] at dv
  have min : 2^(t-e)≤(a-b).natAbs := Nat.le_of_dvd pos dv
  have add : (a-b).natAbs≤a.natAbs+b.natAbs := by
    simpa [sub_eq_add_neg] using Int.natAbs_add_le a (-b)
  have lower := Nat.pow_le_pow_left (min.trans add) 2
  have both := ha.trans (Nat.pow_le_pow_right (by decide : 0<2) tu)
  have upper : (a.natAbs+b.natAbs)^2≤4*2^u := by
    have sq := sq_nonneg ((a.natAbs:ℤ)-b.natAbs)
    zify at hb both ⊢
    nlinarith
  have endp : 2^(2*(t-e))≤2^(u+2) := by
    rw [Nat.mul_comm 2 (t-e),pow_mul,pow_add]
    simpa [mul_comm] using lower.trans upper
  exact (not_le.mpr (Nat.pow_lt_pow_right (by decide : 1<2) room)) endp

theorem common_divisor_gap {c t u j : ℕ} (lt : t<u) (ot : Odd t) (ou : Odd u)
    (cd : c∣jonesConstant t) (cd' : c∣jonesConstant u)
    (lower : 2^(t-2)≤c^(j+1)) : t-2<(u-t+1)*(j+1) := by
  let k := u-t
  have kp : 0<k := by dsimp [k];omega
  have ek : u=t+k := by dsimp [k];omega
  have d1 : c∣2*(2^t+1) := JonesDyadic.constant_relation ot ▸ dvd_mul_of_dvd_right cd 3
  have d2 : c∣2*(2^u+1) := JonesDyadic.constant_relation ou ▸ dvd_mul_of_dvd_right cd' 3
  have cancel := Nat.dvd_sub (dvd_mul_of_dvd_left d1 (2^k)) d2
  have powpos := Nat.one_lt_pow kp.ne' (by decide : 1<2)
  have calcEq : 2*(2^t+1)*2^k-2*(2^u+1)=2*2^k-2 := by
    rw [ek,pow_add]
    have eq : 2*(2^t+1)*2^k=2*(2^t*2^k)+2*2^k := by ring
    rw [eq,Nat.mul_add]
    omega
  rw [calcEq] at cancel
  have cb : c<2^(k+1) := by
    have := Nat.le_of_dvd (by omega : 0<2*2^k-2) cancel
    rw [pow_succ];omega
  have up := lower.trans_lt (Nat.pow_lt_pow_left cb (by omega : j+1≠0))
  rw [← pow_mul] at up
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp up

#print axioms same_small_constant
#print axioms common_divisor_gap
end CunninghamChain.JonesFactorCounting
