import CunninghamJonesLucasCoefficients
import CunninghamJonesCommonOrder

/-! Parity of a complementary factor degree removes candidates from the Lucas bound. -/
namespace CunninghamChain.JonesLucasCoefficients
open Polynomial JonesRoughDegrees
noncomputable section

/-- In an ordered consecutive split the smaller constant belongs to a factor of odd degree. -/
theorem smaller_factor_odd {m j u : ℕ} (hu : 1<u) (hj : Odd j)
    {A B : ℤ[X]} (mon : A.Monic) (split : A*B=jonesSumPolynomial m j)
    (ha : A.coeff 0=(u:ℤ)) (hb : B.coeff 0=((u+1:ℕ):ℤ)) : Odd A.natDegree := by
  by_contra h
  have even := Nat.not_odd_iff_even.mp h
  have signed := jones_factor_complementary_modulus (by obtain ⟨k,h⟩ := hj; omega : 0<j)
    (by omega : 1<u+1) mon split hb
  have neg : (u : ZMod (u+1))= -1 := by
    have eq : ((u+1:ℕ):ZMod (u+1))=0 := ZMod.natCast_self _
    push_cast at eq
    linear_combination eq
  rw [ha,Int.cast_natCast,pow_mul,even.neg_one_pow,one_pow,one_mul,neg,hj.neg_one_pow] at signed
  have zero : ((2:ℕ):ZMod (u+1))=0 := by push_cast; linear_combination -signed
  have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff ..).mp zero)
  omega

/-- In a reducible degree coprime to φ(m), each prime p dividing the larger factor
constant and coprime to the degree must have odd order at some prime dividing the degree. -/
theorem necessary_orders {m j : ℕ} (hm : 3 ≤ m) (hj : 0<j) (cop : j.Coprime m.totient)
    (red : ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ))) :
    ∃ u : ℕ, 1<u ∧ m=u*(u+1) ∧ ∀ p : ℕ, p.Prime → p ∣ u+1 → ¬p ∣ j →
      ∃ q : ℕ, q.Prime ∧ q ∣ j ∧ ¬2 ∣ orderOf (p : ZMod q) := by
  obtain ⟨u,hu,prod,_,_,A,B,mon,split,ha,hb⟩ := consecutive_split_of_reducible hm hj cop red
  refine ⟨u,hu,prod,?_⟩
  intro p hp hv no
  by_contra! all
  let : Fact p.Prime := ⟨hp⟩
  have even := jones_complementary_factor_degree (k:=2) hj
    (prod ▸ dvd_mul_of_dvd_right hv u) no all mon split (by
      rw [hb,Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff ..).mpr hv)
  have odd := (cop.coprime_dvd_right (even_iff_two_dvd.mp (Nat.totient_even hm))).odd_of_right
  exact (Nat.not_even_iff_odd.mpr (smaller_factor_odd hu odd mon split ha hb))
    (even_iff_two_dvd.mpr even)

#print axioms smaller_factor_odd
#print axioms necessary_orders
end
end CunninghamChain.JonesLucasCoefficients
