import CunninghamJonesLocalExponentLift
import CunninghamJonesFourthMultiplier

/-! A common multiplier in a localized part of the modulus and its forced period. -/

namespace CunninghamChain.CyclicJones

/-- If x and y are 1 off the q-primary component, align their q-adic depths.
The resulting common power still has at least k digits of q-power order. -/
theorem local_common_power {q M x y H k : ℕ} [Fact q.Prime] (odd : Odd q)
    (mp : 0<M) (cop : M.Coprime q) (hx : 1<x) (hy : 1<y)
    (xm : x ≡ 1 [MOD M]) (ym : y ≡ 1 [MOD M])
    (xq : q∣x-1) (yq : q∣y-1) (ax : padicValNat q (x-1)≤H) (ay : padicValNat q (y-1)≤H)
    (free : x.Coprime (M*q^H*q^k)) :
    ∃ i z : ℕ, (x:ZMod (M*q^H*q^k))^i=y^z ∧
      ∀ n : ℕ, 0<n → ((y:ZMod (M*q^H*q^k))^z)^n=1 → q^k∣n := by
  let X := q^(H-padicValNat q (x-1))
  let Y := q^(H-padicValNat q (y-1))
  have hp : q.Prime := Fact.out
  obtain ⟨xb,xv,xres⟩ := aligned_height odd hx xq ax
  obtain ⟨yb,yv,yres⟩ := aligned_height odd hy yq ay
  change 1<x^X at xb
  change 1<y^Y at yb
  have hxq : 1≤padicValNat q (x-1) := (padicValNat_dvd_iff_le (by omega : x-1≠0)).mp (by simpa using xq)
  have hH : 0<H := hxq.trans ax
  have qH : 1<q^H := Nat.one_lt_pow hH.ne' hp.one_lt
  have big : 1<M*q^H := qH.trans_le (Nat.le_mul_of_pos_left _ mp)
  have xmod : x^X ≡ 1 [MOD M*q^H] := (Nat.modEq_and_modEq_iff_modEq_mul (cop.pow_right H)).mp
    ⟨by simpa using xm.pow X,xres⟩
  have ymod : y^Y ≡ 1 [MOD M*q^H] := (Nat.modEq_and_modEq_iff_modEq_mul (cop.pow_right H)).mp
    ⟨by simpa using ym.pow Y,yres⟩
  have xdeep : q∣x^X-1 := (dvd_pow_self q hH.ne').trans ((Nat.modEq_iff_dvd' xb.le).mp xres.symm)
  have ydeep : q∣y^Y-1 := (dvd_pow_self q hH.ne').trans ((Nat.modEq_iff_dvd' yb.le).mp yres.symm)
  have ord := order_from_returns (free.pow_left X)
    (Nat.mul_ne_zero (Nat.mul_ne_zero mp.ne' (pow_ne_zero _ hp.ne_zero)) (pow_ne_zero _ hp.ne_zero))
    (fun n hn ret => order_divides_return odd xb xdeep xv hn ret)
  obtain ⟨w,eq⟩ := principal_coverage big (pow_pos hp.pos k) xmod ymod ord
  refine ⟨X*w,Y,by simpa [pow_mul] using eq,?_⟩
  intro n hn ret
  exact order_divides_return odd yb ydeep yv hn (by simpa only [Nat.cast_pow] using ret)

/-- A prime power dividing the lcm of two positive periods already divides one period. -/
theorem period_prime_power {q k u v : ℕ} (hp : q.Prime) (up : 0<u) (vp : 0<v)
    (div : q^k∣u.lcm v) : q^k∣u ∨ q^k∣v := by
  have h := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero up.ne' vp.ne')).mp div
  rw [Nat.factorization_lcm up.ne' vp.ne',Finsupp.sup_apply,le_sup_iff] at h
  exact h.imp (hp.pow_dvd_iff_le_factorization up.ne').mpr (hp.pow_dvd_iff_le_factorization vp.ne').mpr

#print axioms local_common_power
#print axioms period_prime_power

end CunninghamChain.CyclicJones
