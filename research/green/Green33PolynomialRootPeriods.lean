import Green33IrreduciblePrimeSupply
import Mathlib.RingTheory.Polynomial.IntegralNormalization

/-! Sieve periods for a root of any nonconstant integer polynomial,
including nonmonic polynomials and repeated factors. -/
namespace Green33PolynomialBudgets
open Finset Polynomial Green33OrderSieve
open scoped Classical

private theorem integral_factor (F:ℤ[X]) (monic:F.Monic) (pos:0<F.natDegree) :
    ∃ f:ℤ[X],f.Monic ∧ Irreducible (f.map (algebraMap ℤ ℚ)) ∧ f∣F := by
  let φ:=Int.castRingHom ℚ
  have non:¬IsUnit (F.map φ):=not_isUnit_of_natDegree_pos _ (by rw [monic.natDegree_map];exact pos)
  obtain ⟨g,gm,ir,dv⟩:=exists_monic_irreducible_factor (F.map φ) non
  obtain ⟨f,same⟩:=IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ monic dv
  have eq:f.map φ=g:=by simpa [gm.leadingCoeff] using same
  have fm:f.Monic:=(Function.Injective.monic_map_iff (f:=φ) (by exact Int.cast_injective)).mpr (eq ▸ gm)
  exact ⟨f,fm,eq ▸ ir,(map_dvd_map φ (by exact Int.cast_injective) fm).mp (eq ▸ dv)⟩

/-- For every nonconstant polynomial and every lower prime cutoff there are
products of distinct primes of arbitrarily small totient ratio, each carrying
a root of the original polynomial. -/
theorem polynomial_root_period (F:ℤ[X]) (pos:0<F.natDegree) (B:ℕ) {ε:ℝ} (ep:0<ε) :
    ∃ S:Finset ℕ,(∀ p∈S,rootPrime F p ∧ B<p) ∧ ((period S).totient:ℝ)≤ε*period S := by
  have fn:F≠0:=by intro h;simp [h] at pos
  obtain ⟨f,monic,ir,dv⟩:=integral_factor F.integralNormalization (F.monic_integralNormalization fn) (by simpa using pos)
  obtain ⟨S,ok,thin⟩:=irreducible_root_period f monic ir (max B F.leadingCoeff.natAbs) ep
  refine ⟨S,fun p hp=>?_,thin⟩
  obtain ⟨⟨prime,x,root⟩,high⟩:=ok p hp
  let : Fact p.Prime:=⟨prime⟩
  let ι:=Int.castRingHom (ZMod p)
  have pn:ι F.leadingCoeff≠0:=by
    intro zero
    have d:(p:ℤ)∣F.leadingCoeff:=(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero
    have dn:p∣F.leadingCoeff.natAbs:=Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr d)
    have le:=Nat.le_of_dvd (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr fn)) dn
    omega
  have norm:F.integralNormalization.eval₂ ι x=0:=by
    obtain ⟨h,eq⟩:=dv
    rw [eq,eval₂_mul,show f.eval₂ ι x=0 from root,zero_mul]
  let y:=x/(ι F.leadingCoeff)
  have xy:ι F.leadingCoeff*y=x:=by dsimp [y];field_simp
  have eq:=F.integralNormalization_eval₂_leadingCoeff_mul pos ι y
  rw [xy,norm] at eq
  exact ⟨⟨prime,y,(mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ pn)⟩,by omega⟩

#print axioms polynomial_root_period
end Green33PolynomialBudgets
