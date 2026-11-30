import CunninghamJonesFactorResidue

/-! Lifting the constant coefficient with a controlled loss of dyadic precision. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial

abbrev reduction (s : ℕ) := Int.castRingHom (ZMod (2^s))

private theorem remove_scalar {k x : ℤ} {s e : ℕ} (low : ¬(2:ℤ)^e∣k)
    (high : (2:ℤ)^s∣k*x) : (2:ℤ)^(s-e)∣x := by
  rcases eq_or_ne x 0 with rfl|xn
  · exact dvd_zero _
  have kn : k≠0 := fun eq => low (eq ▸ dvd_zero _)
  have a := Int.natAbs_ne_zero.mpr kn
  have b := Int.natAbs_ne_zero.mpr xn
  have conv (h : ℕ) (z : ℤ) : (2:ℕ)^h∣z.natAbs ↔ (2:ℤ)^h∣z := by
    simpa [Int.natAbs_pow] using (Int.natAbs_dvd_natAbs (a:=(2:ℤ)^h) (b:=z))
  apply (conv ..).mp
  rw [Nat.prime_two.pow_dvd_iff_le_factorization b]
  have lo : ¬e≤k.natAbs.factorization 2 := by
    simpa only [← Nat.prime_two.pow_dvd_iff_le_factorization a,conv] using low
  have hi := (conv ..).mpr high
  rw [Int.natAbs_mul,Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero a b),
    Nat.factorization_mul a b,Finsupp.add_apply] at hi
  omega

theorem lifted_constant_of_resultant {t u j s e : ℕ} (ot : Odd t) (ou : Odd u) (st : s≤t) (su : s≤u)
    (sp : 0<s) {A B U V : ℤ[X]} (a : A.Monic) (b : B.Monic) (c : U.Monic) (v : V.Monic)
    (fac : A*B=augmented t j) (fac' : U*V=augmented u j)
    (du : U.natDegree=A.natDegree) (dv : B.natDegree=V.natDegree)
    (cross : ¬(2:ℤ)^e∣A.resultant V) : (2:ℤ)^(s-e)∣A.coeff 0-U.coeff 0 := by
  apply remove_scalar cross
  let : Fact (1<2^s) := ⟨Nat.one_lt_pow sp.ne' (by decide)⟩
  let f := reduction s
  have unit : IsUnit (3:ZMod (2^s)) :=
    (ZMod.isUnit_iff_coprime 3 _).mpr ((by decide : Nat.Coprime 3 2).pow_right s)
  have eq := (unit.map C).mul_left_cancel ((scaled_form (j:=j) ot st).trans (scaled_form ou su).symm)
  rw [← fac,← fac',Polynomial.map_mul,Polynomial.map_mul] at eq
  have res := mixed_constant (a.map f) (b.map f) (c.map f) (v.map f)
    (by simpa only [c.natDegree_map,a.natDegree_map] using du)
    (by simpa only [b.natDegree_map,v.natDegree_map] using dv) eq
  rw [a.natDegree_map,v.natDegree_map,resultant_map_map,coeff_map,coeff_map,← map_sub,← map_mul] at res
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp res

#print axioms lifted_constant_of_resultant
end CunninghamChain.JonesFactorCounting
