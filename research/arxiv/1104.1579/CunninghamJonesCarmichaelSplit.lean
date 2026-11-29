import CunninghamJonesComplementaryOrders
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael

/-! Signed complementary factor constants for degrees whose common divisor
with the Carmichael exponent divides two. -/
namespace CunninghamChain.JonesVieta
open Polynomial ArithmeticFunction

private theorem signed_square {m v j : ℕ} (hj : 0<j) (dv : v∣m)
    (small : j.gcd (carmichael m) ∣ 2) {z : ZMod v} (hz : z^j=1) : z^2=1 := by
  have unit := (isOfFinOrder_iff_pow_eq_one.mpr ⟨j,hj,hz⟩).isUnit
  have d : orderOf z ∣ carmichael v := by
    rw [←unit.unit_spec,orderOf_units]
    exact orderOf_dvd_of_pow_eq_one (pow_carmichael unit.unit)
  exact orderOf_dvd_iff_pow_eq_one.mp ((Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz)
    (d.trans (carmichael_dvd dv))).trans small)

private theorem square_mod {m j u v : ℕ} (hj : 0<j) (hv : 1<v) (dv : v∣m)
    (small : j.gcd (carmichael m) ∣ 2) {A B : ℤ[X]} (ha : A.Monic)
    (ab : A*B=jonesSumPolynomial m j) (au : A.coeff 0=(u:ℤ)) (bv : B.coeff 0=(v:ℤ)) :
    u^2 ≡ 1 [MOD v] := by
  have signed := jones_factor_complementary_modulus hj hv ha ab bv
  rw [au,Int.cast_natCast,pow_mul,←mul_pow] at signed
  have sq := signed_square hj dv small signed
  rw [mul_pow,←pow_mul,Nat.mul_comm A.natDegree 2,pow_mul,neg_one_sq,one_pow,one_mul] at sq
  exact (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using sq)

/-- A single ordered pair of factor constants satisfies the two reciprocal
quadratic congruences and both degree-plus-one power conditions. -/
theorem square_split_of_reducible {m j : ℕ} (hm : 3 ≤ m) (hj : 0<j)
    (small : j.gcd (carmichael m) ∣ 2)
    (red : ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ))) :
    ∃ u v : ℕ, 1<u ∧ u≤v ∧ m=u*v ∧ u^2 ≡ 1 [MOD v] ∧ v^2 ≡ 1 [MOD u] ∧
      (u:ZMod (m-1))^(j+1)=1 ∧ (v:ZMod (m-1))^(j+1)=1 := by
  by_contra none
  apply red
  obtain ⟨degree,monic⟩ := jonesSumPolynomial_shape m j
  have mon := monic hj
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp
  apply mon.irreducible_iff_natDegree.mpr
  refine ⟨fun h => by rw [h,natDegree_one] at degree; omega,?_⟩
  intro A B ha hb hab
  by_contra! hd
  have data (D : ℤ[X]) (hD : D.Monic) (nonc : D.natDegree≠0) (div : D∣jonesSumPolynomial m j) :
      1<D.coeff 0 ∧ (D.coeff 0:ZMod (m-1))^(j+1)=1 := by
    have abs := jones_factor_constant_gt_one (by omega) hD div (Nat.pos_of_ne_zero nonc)
    obtain ⟨pos,pow⟩ := jones_factor_constant_congruence hm hj hD (Nat.pos_of_ne_zero nonc) div
    exact ⟨by omega,pow⟩
  obtain ⟨ap,pa⟩ := data A ha hd.1 (hab ▸ dvd_mul_right ..)
  obtain ⟨bp,pb⟩ := data B hb hd.2 (hab ▸ dvd_mul_left ..)
  let u := (A.coeff 0).toNat
  let v := (B.coeff 0).toNat
  have au : A.coeff 0=(u:ℤ) := by dsimp [u]; omega
  have bv : B.coeff 0=(v:ℤ) := by dsimp [v]; omega
  have prod : u*v=m := by
    have eq := congrArg (fun F : ℤ[X] => F.coeff 0) hab
    simp [mul_coeff_zero,jonesSumPolynomial,finsetSum_coeff,coeff_X_pow,au,bv] at eq
    exact_mod_cast eq
  have a := square_mod hj (by omega : 1<v) (prod ▸ dvd_mul_left ..) small ha hab au bv
  have b := square_mod hj (by omega : 1<u) (prod ▸ dvd_mul_right ..) small hb
    ((mul_comm B A).trans hab) bv au
  rw [au,Int.cast_natCast] at pa
  rw [bv,Int.cast_natCast] at pb
  apply none
  rcases le_total u v with h|h
  · exact ⟨u,v,by omega,h,prod.symm,a,b,pa,pb⟩
  · exact ⟨v,u,by omega,h,prod.symm.trans (mul_comm ..),b,a,pb,pa⟩

#print axioms square_split_of_reducible
end CunninghamChain.JonesVieta
