import CunninghamJonesReflectedFactors

/-! Finite-field degree residues for complementary factors, retaining individual
cyclotomic factors in a composite degree. -/
namespace CunninghamChain.CyclicJones
open Polynomial
open scoped Polynomial

theorem complement_dvd_repunit {p m j : ℕ} [Fact p.Prime]
    (pm : p∣m) {A B : ℤ[X]} (ab : A*B=jonesSumPolynomial m j)
    (zero : (B.coeff 0 : ZMod p)=0) :
    A.map (Int.castRingHom (ZMod p)) ∣ ∑ i ∈ Finset.range j, (X:(ZMod p)[X])^i := by
  let f := Int.castRingHom (ZMod p)
  let G : (ZMod p)[X] := ∑ i ∈ Finset.range j, X^i
  have hm : f (m:ℤ)=0 := by simpa [f] using (ZMod.natCast_eq_zero_iff m p).mpr pm
  have eq : (jonesSumPolynomial m j).map f=X*G := by
    simp only [jonesSumPolynomial,Polynomial.map_add,map_C,Polynomial.map_sum,Polynomial.map_pow,
      Polynomial.map_mul,map_X,hm,C_0,zero_add,G,Finset.mul_sum,pow_succ']
  obtain ⟨b,hb⟩ := X_dvd_iff.mpr (show (B.map f).coeff 0=0 by simpa [coeff_map,f] using zero)
  rw [←ab,Polynomial.map_mul,hb] at eq
  exact ⟨b,(mul_left_cancel₀ (X_ne_zero : (X:(ZMod p)[X])≠0) (by
    calc
      X*(A.map f*b)=A.map f*(X*b) := by ring
      _ = X*G := eq)).symm⟩

theorem cyclotomic_divisor_degree {p n : ℕ} [Fact p.Prime] (cop : p.Coprime n)
    {A : (ZMod p)[X]} (dv : A∣cyclotomic n (ZMod p)) : orderOf (p:ZMod n)∣A.natDegree := by
  induction A using WfDvdMonoid.induction_on_irreducible with
  | zero => exact False.elim (cyclotomic_ne_zero n _ (zero_dvd_iff.mp dv))
  | unit u hu => rw [natDegree_eq_zero_of_isUnit hu];exact dvd_zero _
  | mul a i ha hi ih =>
    have di := (dvd_mul_right i a).trans dv
    have da := (dvd_mul_left a i).trans dv
    have deg := natDegree_of_dvd_cyclotomic_of_irreducible (p:=p) (f:=1)
      (K:=ZMod p) (by simp) cop di hi
    have e : i.natDegree=orderOf (p:ZMod n) := by simpa [←orderOf_units] using deg
    rw [natDegree_mul hi.ne_zero ha,e]
    exact dvd_add (dvd_refl _) (ih da)

theorem order_prime_factor {R : Type*} [Monoid R] (x : R) {q e : ℕ} (qp : q.Prime)
    (period : x^(q*e)=1) (short : x^e≠1) : q∣orderOf x := by
  by_contra no
  have primeTo := (qp.coprime_iff_not_dvd.mpr no).symm
  have div := primeTo.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one period)
  exact short (orderOf_dvd_iff_pow_eq_one.mp div)

#print axioms complement_dvd_repunit
#print axioms cyclotomic_divisor_degree
end CunninghamChain.CyclicJones
