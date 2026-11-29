import Green33AbelianPrimeFactors

/-! Two distinct prime divisors of the order of a finite abelian group
supply a single quotient onto both prime fields. -/
namespace Green33PolynomialRigidity
open Green33AbelianDefect

theorem two_prime_quotient (G:Type*) [AddCommGroup G] [Fintype G] {p l:ℕ}
    (pp:p.Prime) (lp:l.Prime) (distinct:p≠l) (pd:p∣Fintype.card G) (ld:l∣Fintype.card G) :
    ∃ π:G→+(ZMod p × ZMod l),Function.Surjective π := by
  classical
  let :Fact p.Prime:=⟨pp⟩
  let :Fact l.Prime:=⟨lp⟩
  obtain ⟨f,onto⟩:=prime_quotient G pp pd
  obtain ⟨g,onto'⟩:=prime_quotient G lp ld
  have left:(l:ZMod p)≠0:=by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun d=>distinct ((Nat.prime_dvd_prime_iff_eq pp lp).mp d)
  have right:(p:ZMod l)≠0:=by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun d=>distinct ((Nat.prime_dvd_prime_iff_eq lp pp).mp d).symm
  refine ⟨f.prod g,fun ⟨a,b⟩=>?_⟩
  obtain ⟨u,hu⟩:=onto (a/l)
  obtain ⟨v,hv⟩:=onto' (b/p)
  refine ⟨l • u+p • v,?_⟩
  apply Prod.ext
  · change f (l • u+p • v)=a
    rw [map_add,map_nsmul,map_nsmul,hu,nsmul_eq_mul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,add_zero]
    field_simp
  · change g (l • u+p • v)=b
    rw [map_add,map_nsmul,map_nsmul,hv,nsmul_eq_mul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,zero_add]
    field_simp

#print axioms two_prime_quotient
end Green33PolynomialRigidity
