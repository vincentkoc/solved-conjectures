import CunninghamJonesDyadicNormRange
import CunninghamJonesParameterLacunarity

/-! Exceptional parameters in the prescribed Jones family, independent of an integral-point table. -/
namespace CunninghamChain.JonesPellGap

open JonesParameterGap Polynomial

private theorem half_norm {t : ℕ} (ht : exceptional t) :
    ∃ h v : ℕ, 3 ≤ h ∧ 2*h=t+3 ∧ 3*v^2=(2^h)^2+11 := by
  obtain ⟨lo,odd,j,hj,cp,red⟩ := ht
  obtain ⟨u,_,eq⟩ := norm_of_reducible lo odd hj cp red
  obtain ⟨k,rfl⟩ := odd
  refine ⟨k+2,2*u+1,by omega,by omega,?_⟩
  simpa only [←pow_mul,show (k+2)*2=2*k+1+3 by omega] using eq

theorem exceptional_exponential_gap {t t' : ℕ} (ht : exceptional t) (ht' : exceptional t')
    (lt : t<t') : 2^((t+1)/2)<t'+3 := by
  obtain ⟨h,u,hlo,he,aa⟩ := half_norm ht
  obtain ⟨l,v,_,le,bb⟩ := half_norm ht'
  have bound := norm_exponent_gap hlo (by omega : h < l) aa bb
  rw [show (t+1)/2=h-1 by omega]
  omega

theorem exceptional_location {t : ℕ} (ht : exceptional t) :
    t=3 ∨ t=9 ∨ 2*plusIndex<t+15 := by
  obtain ⟨h,v,hlo,he,eq⟩ := half_norm ht
  have := dyadic_norm_classification (by omega : 2 ≤ h) eq
  omega

/-- Every coprime degree at every other odd parameter through ten to the seventy-sixth is irreducible. -/
theorem coprime_degree_irreducible {t j : ℕ} (lo : 3 ≤ t) (odd : Odd t) (bound : t ≤ 10^76)
    (t3 : t≠3) (t9 : t≠9) (hj : 0<j) (cp : j.Coprime (jonesConstant t).totient) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ)) := by
  by_contra red
  have loc := exceptional_location (t:=t) ⟨lo,odd,j,hj,cp,red⟩
  have large : 10^76+15 ≤ 2*plusIndex := by decide +kernel
  omega

#print axioms exceptional_exponential_gap
#print axioms exceptional_location
#print axioms coprime_degree_irreducible
end CunninghamChain.JonesPellGap
