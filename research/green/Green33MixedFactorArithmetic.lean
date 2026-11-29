import Green33GapPrimeUnits
import Green33ExceptionalQuotientSigns

/-! Opposite choices of large prime divisors of the two factors force
a failure of the single-sign congruence at the paired quotient. -/
namespace Green33PolynomialRigidity

theorem remove_fixed_factor {p q:ℕ} (pp:p.Prime) {u:ℤ} (un:u≠0) (high:u.natAbs<p)
    (dv:(p:ℤ)∣u*(q:ℤ)) : p∣q := by
  have pi:Prime (p:ℤ):=Int.prime_iff_natAbs_prime.mpr pp
  rcases pi.dvd_mul.mp dv with bad|good
  · exact (large_not_dvd un high bad).elim
  exact Int.natCast_dvd_natCast.mp good

private theorem no_both {p d j k q:ℕ} (dp:0<d) (ph:primeCutoff d j<p) (pp:p.Prime)
    (gap:k^2+2=2*q+j) (pd:p∣q) (v:ℤ)
    (a:(p:ℤ)∣(d:ℤ)*(2*k+1)-2*v) (b:(p:ℤ)∣(d:ℤ)*(2*k+1)+2*v) : False := by
  have sum:=dvd_add a b
  rw [show (d:ℤ)*(2*k+1)-2*v+(d*(2*k+1)+2*v)=2*(d*(2*k+1)) by ring] at sum
  have high:2<p:=(le_max_left ..).trans_lt ph
  have dv:p∣d*(2*k+1):=remove_fixed_factor pp (by decide : (2:ℤ)≠0) high (by exact_mod_cast sum)
  exact (pp.coprime_iff_not_dvd.mp (gap_coprime dp ph pp gap pd).symm) dv

theorem mixed_sign_impossible {p l d j k q:ℕ} (dp:0<d) (ph:primeCutoff d j<p) (lh:primeCutoff d j<l)
    (pp:p.Prime) (lp:l.Prime) (gap:k^2+2=2*q+j) (pd:p∣q) (ld:l∣q) (v:ℤ)
    (minus:(p:ℤ)∣(d:ℤ)*(2*k+1)-2*v) (plus:(l:ℤ)∣(d:ℤ)*(2*k+1)+2*v) :
    ¬signHit (p*l) k d v := by
  have pdiv:(p:ℤ)∣((p*l:ℕ):ℤ):=by exact_mod_cast dvd_mul_right p l
  have ldiv:(l:ℤ)∣((p*l:ℕ):ℤ):=by exact_mod_cast dvd_mul_left l p
  rintro (neg|pos)
  · exact no_both dp lh lp gap ld v (ldiv.trans neg) plus
  exact no_both dp ph pp gap pd v minus (pdiv.trans pos)

theorem single_sign_divides {p k q d:ℕ} (pd:p∣q) (v t:ℤ)
    (prod:((d:ℤ)*(2*k+1)-2*v)*(d*(2*k+1)+2*v)=8*d^2*q+t)
    (sign:signHit p k d v) : (p:ℤ)∣t := by
  have qq:(p:ℤ)∣(q:ℤ):=by exact_mod_cast pd
  have dv:(p:ℤ)∣((d:ℤ)*(2*k+1)-2*v)*(d*(2*k+1)+2*v):=by
    rcases sign with a|b
    · exact dvd_mul_of_dvd_left a _
    exact dvd_mul_of_dvd_right b _
  rw [prod] at dv
  exact (dvd_add_right (dvd_mul_of_dvd_right qq _)).mp dv

#print axioms mixed_sign_impossible
#print axioms single_sign_divides
end Green33PolynomialRigidity
