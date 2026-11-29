import CunninghamPairedDivisorLevels

/-! When the dyadic order fails to lift at the prime square, a unit seed
congruent to one modulo q eliminates every hit modulo q squared. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset

private theorem order_modEq {m i : ℕ} :
    orderOf (2:ZMod m)∣i ↔ 2^i ≡ 1 [MOD m] := by
  rw [orderOf_dvd_iff_pow_eq_one,←ZMod.natCast_eq_natCast_iff];simp

theorem square_order_dichotomy {q : ℕ} (prime : q.Prime) (odd : 2 < q)
    (full : orderOf (2:ZMod q)=q-1) :
    orderOf (2:ZMod (q^2))=q-1 ∨ orderOf (2:ZMod (q^2))=q*(q-1) := by
  let d := orderOf (2:ZMod (q^2))
  have pos : 0 < q-1 := by omega
  have cd : 2^(d:ℕ) ≡ 1 [MOD q^2] := order_modEq.mp (dvd_refl d)
  have pdiv : q-1∣d := full ▸ order_modEq.mpr (cd.of_dvd (dvd_pow_self q (by decide)))
  have cop : Nat.Coprime 2 q := (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) odd)).symm
  have upper : d∣q*(q-1) := by
    apply order_modEq.mpr
    simpa [Nat.totient_prime_pow_succ prime] using Nat.ModEq.pow_totient (cop.pow_right 2)
  obtain ⟨v,hv⟩ := pdiv
  have dvd : v∣q := Nat.dvd_of_mul_dvd_mul_left pos (by simpa only [←hv,Nat.mul_comm (q-1) q] using upper)
  rcases prime.eq_one_or_self_of_dvd v dvd with h|h
  · exact Or.inl (by simpa [d,h] using hv)
  · exact Or.inr (by simpa [d,h,Nat.mul_comm] using hv)

theorem missed_square {q : ℕ} (prime : q.Prime) (odd : 2 < q)
    (full : orderOf (2:ZMod q)=q-1) (flat : orderOf (2:ZMod (q^2))=q-1) (k : ℕ) :
    levelHits (q^2) k (q+1)=0 := by
  have eqq : (q:ZMod q)=0 := ZMod.natCast_self q
  have modq : ((q+1:ℕ):ZMod q)=1 := by push_cast;rw [eqq,zero_add]
  have nodiv := Nat.not_dvd_of_pos_of_lt (by decide : 0<2) odd
  have unit : IsUnit (2:ZMod (q^2)) := by
    exact_mod_cast (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=2) prime (by decide : 0<2)).mpr nodiv
  have qsq : q∣q^2 := dvd_pow_self q (by decide)
  have noPlus (i : ℕ) : ¬q^2∣firstKindTerm (q+1) i := by
    intro h
    have lower := qsq.trans h
    rw [←ZMod.natCast_eq_zero_iff,first_mod,modq,sub_eq_zero] at lower
    have pd : q-1∣i+1 := by
      rw [←full,orderOf_dvd_iff_pow_eq_one,pow_succ];norm_num at lower ⊢;exact lower
    have raised : (2:ZMod (q^2))^(i+1)=1 := orderOf_dvd_iff_pow_eq_one.mp (flat ▸ pd)
    rw [←ZMod.natCast_eq_zero_iff,first_mod] at h
    push_cast at h
    rw [pow_succ (2:ZMod (q^2)) i] at raised
    have killed : (2:ZMod (q^2))^i*(q:ℕ)=0 := by linear_combination h-raised
    have z := (unit.pow i).mul_right_inj.mp (killed.trans (mul_zero _).symm)
    have impossible := (ZMod.natCast_eq_zero_iff q (q^2)).mp z
    exact Nat.not_dvd_of_pos_of_lt prime.pos (by nlinarith [prime.two_le]) impossible
  have noMinus (i : ℕ) : ¬q^2∣secondKindTerm (q+1) i := by
    intro h
    have lower := qsq.trans h
    rw [←ZMod.natCast_eq_zero_iff,second_mod (by omega : 0<q+1),modq] at lower
    let : Fact (1 < q) := ⟨by omega⟩
    simp at lower
  simp [levelHits,noPlus,noMinus]

#print axioms missed_square
#print axioms square_order_dichotomy
end CunninghamChain.PairedFixedDivisor
