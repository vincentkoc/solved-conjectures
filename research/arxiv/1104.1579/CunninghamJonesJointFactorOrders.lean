import CunninghamJonesVietaDegrees
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael

/-! The same ordered factor pair controls the Carmichael exponents at m and m−1. -/
namespace CunninghamChain.JonesOrderSparsity
open Polynomial ArithmeticFunction

private theorem gcd_power {q M j : ℕ} (hq : q ∣ M) (hj : 0 < j)
    {z : ZMod q} (hz : z^j=1) : z^(j.gcd (carmichael M))=1 := by
  have unit := (isOfFinOrder_iff_pow_eq_one.mpr ⟨j,hj,hz⟩).isUnit
  have d : orderOf z ∣ carmichael q := by
    rw [←unit.unit_spec,orderOf_units]
    exact orderOf_dvd_of_pow_eq_one (pow_carmichael unit.unit)
  exact orderOf_dvd_iff_pow_eq_one.mp
    (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz) (d.trans (carmichael_dvd hq)))

private theorem ordered_factor {m j u v : ℕ} (hm : 3 ≤ m) (hj : 0 < j)
    {A B : ℤ[X]} (ha : A.Monic) (hab : A*B=jonesSumPolynomial m j) (hd : 0<A.natDegree)
    (au : A.coeff 0=(u:ℤ)) (bv : B.coeff 0=(v:ℤ)) (hv : 1<v) (prod : u*v=m) :
    u.Coprime v ∧ u^(2*j.gcd (carmichael m)) ≡ 1 [MOD v] ∧
    u^((j+1).gcd (carmichael (m-1))) ≡ 1 [MOD (m-1)] := by
  have signed := jones_factor_complementary_modulus hj hv ha hab bv
  rw [au,Int.cast_natCast,pow_mul,←mul_pow] at signed
  have sq := congrArg (fun x : ZMod v => x^2) (gcd_power (prod ▸ dvd_mul_left ..) hj signed)
  simp only [←pow_mul,mul_pow,one_pow] at sq
  have evenSign (e d : ℕ) : (-1:ZMod v)^(e*d*2)=1 := by
    rw [Nat.mul_comm (e*d) 2,pow_mul,neg_one_sq,one_pow]
  rw [evenSign,one_mul,Nat.mul_comm (j.gcd _) 2] at sq
  have positive : 0 < 2*j.gcd (carmichael m) := Nat.mul_pos (by decide) (Nat.gcd_pos_of_pos_left _ hj)
  have unit := (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,positive,sq⟩).isUnit
  have plus := (jones_factor_constant_congruence hm hj ha hd (hab ▸ dvd_mul_right ..)).2
  rw [au,Int.cast_natCast] at plus
  refine ⟨(ZMod.isUnit_iff_coprime ..).mp unit,(ZMod.natCast_eq_natCast_iff ..).mp ?_,
    (ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  · simpa only [Nat.cast_pow,Nat.cast_one] using sq
  · simpa only [Nat.cast_pow,Nat.cast_one] using gcd_power (dvd_refl _) (Nat.succ_pos j) plus

/-- One ordered pair of factor constants has the two complementary power congruences
and the shifted power congruence at the smaller constant. -/
theorem paired_factor_orders {m j : ℕ} (hm : 3 ≤ m) (hj : 0 < j)
    (red : ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ))) :
    ∃ u v : ℕ, 1 < u ∧ u ≤ v ∧ u*v=m ∧ u.Coprime v ∧
      u^(2*j.gcd (carmichael m)) ≡ 1 [MOD v] ∧ v^(2*j.gcd (carmichael m)) ≡ 1 [MOD u] ∧
      u^((j+1).gcd (carmichael (m-1))) ≡ 1 [MOD (m-1)] := by
  by_contra none
  apply red
  obtain ⟨degree,monic⟩ := jonesSumPolynomial_shape m j
  have mon := monic hj
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp
  apply mon.irreducible_iff_natDegree.mpr
  refine ⟨fun h => by rw [h,natDegree_one] at degree; omega,?_⟩
  intro A B ha hb hab
  by_contra! hd
  have pos (D : ℤ[X]) (hD : D.Monic) (hn : D.natDegree ≠ 0) (div : D∣jonesSumPolynomial m j) :
      1<D.coeff 0 := by
    have a := jones_factor_constant_gt_one (by omega) hD div (Nat.pos_of_ne_zero hn)
    have b := (jones_factor_constant_congruence hm hj hD (Nat.pos_of_ne_zero hn) div).1
    omega
  have ap := pos A ha hd.1 (hab ▸ dvd_mul_right ..)
  have bp := pos B hb hd.2 (hab ▸ dvd_mul_left ..)
  let u := (A.coeff 0).toNat
  let v := (B.coeff 0).toNat
  have au : A.coeff 0=(u:ℤ) := by dsimp [u]; omega
  have bv : B.coeff 0=(v:ℤ) := by dsimp [v]; omega
  have prod : u*v=m := by
    have h := congrArg (fun D : ℤ[X] => D.coeff 0) hab
    simp [mul_coeff_zero,jonesSumPolynomial,finsetSum_coeff,coeff_X_pow,au,bv] at h
    exact_mod_cast h
  have swap := (Nat.mul_comm v u).trans prod
  obtain ⟨cop,left,shift⟩ := ordered_factor hm hj ha hab (by omega) au bv (by omega) prod
  obtain ⟨cop',right,shift'⟩ := ordered_factor hm hj hb ((mul_comm B A).trans hab)
    (by omega) bv au (by omega) swap
  rcases le_total u v with huv|hvu
  · exact none ⟨u,v,by omega,huv,prod,cop,left,right,shift⟩
  · exact none ⟨v,u,by omega,hvu,swap,cop',right,left,shift'⟩

/-- The smaller factor constant meets both power conditions after cutting each
degree exponent by the Carmichael function of the corresponding modulus. -/
theorem factor_orders {m j : ℕ} (hm : 3 ≤ m) (hj : 0 < j)
    (red : ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ))) :
    ∃ u v : ℕ, 1 < u ∧ u ≤ v ∧ u*v=m ∧ u.Coprime v ∧
      u^(2*j.gcd (carmichael m)) ≡ 1 [MOD v] ∧
      u^((j+1).gcd (carmichael (m-1))) ≡ 1 [MOD (m-1)] := by
  obtain ⟨u,v,hu,le,prod,cop,left,_,shift⟩ := paired_factor_orders hm hj red
  exact ⟨u,v,hu,le,prod,cop,left,shift⟩

#print axioms factor_orders

private theorem shifted_order_exceeds_three {u v d : ℕ} (hu : 1 < u) (le : u ≤ v)
    (cop : u.Coprime v) (hd : 0 < d) (pow : u^d ≡ 1 [MOD (u*v-1)]) : 4 ≤ d := by
  have lt : u < v := by
    by_contra! h
    obtain rfl := le_antisymm le h
    simp_all
  have gap := Nat.mul_le_mul_left u (show u+1 ≤ v by omega)
  have size : u^2 < u*v-1 := by nlinarith [Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega) : 0 < u*v)]
  have vlt : v < u*v-1 := by
    have h := Nat.mul_le_mul_right v (show 2 ≤ u by omega)
    omega
  have ult := lt.trans vlt
  by_contra! h
  interval_cases d
  · simp only [pow_one] at pow
    have := pow.eq_of_lt_of_lt ult (by omega)
    omega
  · have := pow.eq_of_lt_of_lt size (by omega)
    nlinarith
  · have pv : (u:ZMod (u*v-1)) * (v:ZMod (u*v-1)) = 1 := by
      have eq : u*v = (u*v-1)+1 := by omega
      have z := congrArg (fun n : ℕ => (n:ZMod (u*v-1))) eq
      simpa only [Nat.cast_mul,Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add] using z
    have pu : (u:ZMod (u*v-1))^3=1 := by
      simpa using (ZMod.natCast_eq_natCast_iff ..).mpr pow
    have mod : u^2 ≡ v [MOD (u*v-1)] := (ZMod.natCast_eq_natCast_iff ..).mp (by
      push_cast
      calc
        (u:ZMod (u*v-1))^2 = (u:ZMod (u*v-1))^2 * ((u:ZMod (u*v-1))*v) := by rw [pv,mul_one]
        _ = (u:ZMod (u*v-1))^3*v := by ring
        _ = _ := by rw [pu,one_mul])
    have eq := mod.eq_of_lt_of_lt size vlt
    have dvd := Nat.dvd_gcd (dvd_refl u) (show u∣v from eq ▸ dvd_pow_self _ (by decide))
    rw [cop.gcd_eq_one] at dvd
    have := Nat.le_of_dvd (by decide : 0<1) dvd
    omega

/-- Reducibility requires gcd(j+1, λ(m−1)) ≥ 4 for every m ≥ 3. -/
theorem shifted_gcd_lower {m j : ℕ} (hm : 3 ≤ m) (hj : 0 < j)
    (red : ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ))) :
    4 ≤ (j+1).gcd (carmichael (m-1)) := by
  obtain ⟨u,v,hu,le,rfl,cop,_,pow⟩ := factor_orders hm hj red
  exact shifted_order_exceeds_three hu le cop (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos j)) pow

#print axioms shifted_gcd_lower

/-- The reducible cubic at 21 attains the universal lower bound. -/
theorem sharp_at_twenty_one : Nat.gcd 4 (carmichael 20) = 4 ∧
    ¬Irreducible ((jonesSumPolynomial 21 3).map (Int.castRingHom ℚ)) := by
  have h := carmichael_mul (by decide : Nat.Coprime 4 5)
  have five := carmichael_pow_of_prime_ne_two 1 (by decide : Nat.Prime 5) (by decide)
  rw [pow_one] at five
  have four : carmichael 4=2 := carmichael_two_pow_of_le_two (by decide : 2 ≤ 2)
  change carmichael 20=_ at h
  exact ⟨by rw [h,five,four]; decide,JonesVieta.gcd_three_counterexample.2.1⟩

#print axioms sharp_at_twenty_one
end CunninghamChain.JonesOrderSparsity
