import CunninghamJonesQuadraticConjugateWitness
import CunninghamJonesDegreeTwentySixBound
import CunninghamJonesDegreeTwentySixParameterSieve
import CunninghamJonesCofactorDegreeTest

/-! Jones's polynomial reducibility conjecture holds at degree twenty-six for every odd parameter. -/
namespace CunninghamChain.JonesQuadraticTrace
open JonesDegreeTests Polynomial

theorem trace_cutoff {m : ℕ} (hm : 2 ≤ m) {A : ℤ[X]} (mon : A.Monic)
    (deg : A.natDegree=2) (dv : A ∣ jonesSumPolynomial m 26) : m ≤ 26*bezoutConstant^13 := by
  obtain ⟨s,b,z,zz,nz,tr,norm,rad,root,aff⟩ := root_data hm mon deg dv
  have bpos : 0 ≤ b := by exact_mod_cast ((sq_nonneg ‖z‖).trans_eq norm.symm : (0:ℝ) ≤ b)
  lift b to ℕ using bpos
  exact quadratic_height hm (by simpa using zz) nz tr (by simpa using norm) rad root aff

set_option exponentiation.threshold 8192 in
set_option maxRecDepth 16000 in
theorem parameter_cutoff {t : ℕ} (odd : Odd t) {A : ℤ[X]} (mon : A.Monic)
    (deg : A.natDegree=2) (dv : A ∣ jonesSumPolynomial (jonesConstant t) 26) : t ≤ 6931 := by
  have rel:=parameter_relation odd
  have even:=parameter_four odd.pos odd
  have mx:=trace_cutoff (by omega : 2 ≤ jonesConstant t) mon deg dv
  by_contra! late
  have exp : 2^6932 ≤ (2:ℕ)^t := Nat.pow_le_pow_right (by decide) late
  have numeric : 3*(26*bezoutConstant^13)<2^6932 := by decide +kernel
  omega

theorem order_thirteen : orderOf (2:ZMod 13)=12 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide)
  intro p pp dv
  have le:=Nat.le_of_dvd (by decide : 0<12) dv
  have cases : p=2 ∨ p=3 := by interval_cases p <;> norm_num at *
  rcases cases with rfl|rfl <;> decide

theorem all_parameters {t : ℕ} (odd : Odd t) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) 26).map (Int.castRingHom ℚ)) := by
  apply (irreducible_iff_no_block_divisor (q:=13) (parameter_four odd.pos odd)
    (by decide) (by decide) order_thirteen 1).mpr
  rintro ⟨A,mon,deg,dv⟩
  exact absent_below_bound odd (parameter_cutoff odd mon deg dv) mon dv deg

theorem paper_degree_twenty_six (k : ℕ) :
    let t := 2*((k+2)/2)+1
    Irreducible ((jonesSumPolynomial (jonesConstant t) 26).map (Int.castRingHom ℚ)) ↔ 26≠t := by
  dsimp only
  exact ⟨fun _=> by omega,fun _=>all_parameters ⟨_,rfl⟩⟩

#print axioms all_parameters
end CunninghamChain.JonesQuadraticTrace
