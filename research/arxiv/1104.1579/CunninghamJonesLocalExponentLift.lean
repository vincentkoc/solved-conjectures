import CunninghamJonesFourthOddLifts

/-! Match two principal residues at the same odd prime-power depth. -/

namespace CunninghamChain.CyclicJones

theorem return_height {q b n : ℕ} [Fact q.Prime] (odd : Odd q) (big : 1<b)
    (hit : q∣b-1) (hn : 0<n) :
    padicValNat q (b^n-1) = padicValNat q (b-1) + padicValNat q n := by
  have hp : q.Prime := Fact.out
  have free : ¬q∣b := by
    intro dv
    have one : q∣b-(b-1) := Nat.dvd_sub dv hit
    exact hp.not_dvd_one (by simpa [show b-(b-1)=1 by omega] using one)
  simpa using padicValNat.pow_sub_pow (x:=b) (y:=1) odd big hit free hn.ne'

theorem aligned_height {q b H : ℕ} [Fact q.Prime] (odd : Odd q) (big : 1<b)
    (hit : q∣b-1) (bound : padicValNat q (b-1)≤H) :
    let n := q^(H-padicValNat q (b-1))
    1<b^n ∧ padicValNat q (b^n-1)=H ∧ b^n ≡ 1 [MOD q^H] := by
  let n := q^(H-padicValNat q (b-1))
  have hp : q.Prime := Fact.out
  have np : 0<n := pow_pos hp.pos _
  have z := return_height odd big hit np
  have v : padicValNat q n=H-padicValNat q (b-1) := padicValNat.prime_pow _
  have eq : padicValNat q (b^n-1)=H := by omega
  have high := Nat.one_lt_pow np.ne' big
  exact ⟨high,eq,((Nat.modEq_iff_dvd' high.le).mpr
    ((padicValNat_dvd_iff_le (by omega : b^n-1≠0)).mpr eq.ge)).symm⟩

theorem order_divides_return {q b H k M n : ℕ} [Fact q.Prime] (odd : Odd q)
    (big : 1<b) (hit : q∣b-1) (depth : padicValNat q (b-1)=H) (hn : 0<n)
    (unit : (b:ZMod (M*q^H*q^k))^n=1) : q^k∣n := by
  have ret : b^n ≡ 1 [MOD M*q^H*q^k] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using unit)
  have high := Nat.one_lt_pow hn.ne' big
  have dv := (Nat.modEq_iff_dvd' high.le).mp ret.symm
  have d : q^(H+k)∣M*q^H*q^k := ⟨M,by rw [pow_add];ring⟩
  have val := (padicValNat_dvd_iff_le (by omega : b^n-1≠0)).mp (d.trans dv)
  have z := return_height odd big hit hn
  exact (padicValNat_dvd_iff_le hn.ne').mpr (by omega)

#print axioms return_height
#print axioms aligned_height
#print axioms order_divides_return

end CunninghamChain.CyclicJones
