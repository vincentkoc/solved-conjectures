import CunninghamJonesQuarticOrbitCoverage
import Lean

/-! Compare the quartic-divisor degree cases with the published question and canonical integer chains. -/
set_option pp.fullNames true
open CunninghamChain CunninghamChain.JonesQuarticTest Polynomial Finset
open scoped Classical Polynomial

open Lean in
run_cmd do
  let env ← getEnv
  let modules : List Name := [`CunninghamJonesQuarticHornerSieve,`CunninghamJonesQuarticDegreeProgressions,`CunninghamJonesQuarticPeriodChecks,`CunninghamJonesQuarticResidueFamilies,`CunninghamJonesQuarticOrbitArithmetic,`CunninghamJonesQuarticPackedStates,`CunninghamJonesQuarticOrbitCertificates,`CunninghamJonesQuarticCertifiedCases,`CunninghamJonesQuarticOrbitDigit1,`CunninghamJonesQuarticOrbitDigit2,`CunninghamJonesQuarticOrbitDigit3,`CunninghamJonesQuarticOrbitDigit4,`CunninghamJonesQuarticOrbitDigit5,`CunninghamJonesQuarticOrbitDigit6,`CunninghamJonesQuarticOrbitCoverage]
  for modName in modules do
    let some idx := env.getModuleIdx? modName | throwError "missing module {modName}"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      unless env.contains n && env.getModuleIdxFor? n == some idx do
        throwError "declaration owner mismatch {modName} {n}"


example (p k : ℕ) : IsFirstKindChainOfLength p k ↔
    0 < k ∧ (∀ i < k,(firstKindTerm p i).Prime) ∧ ¬(firstKindTerm p k).Prime := Iff.rfl
example (p k : ℕ) : IsSecondKindChainOfLength p k ↔
    0 < k ∧ (∀ i < k,(secondKindTerm p i).Prime) ∧ ¬(secondKindTerm p k).Prime := Iff.rfl
#check (infinitely_many_firstKind_chains : ∀ k : ℕ, 0 < k → Set.Infinite {p : ℕ | IsFirstKindChainOfLength p k})
#check (infinitely_many_secondKind_chains : ∀ k : ℕ, 0 < k → Set.Infinite {p : ℕ | IsSecondKindChainOfLength p k})

example (t : ℕ) : jonesConstant t=2*((2^t+1)/3) := rfl
example (m j : ℕ) : jonesSumPolynomial m j=C (m:ℤ)+∑ i∈range j,X^(i+1) := rfl


example {t : ℕ} (ot : Odd t) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) 12).map (Int.castRingHom ℚ)) := all_degree_twelve ot
example {q t : ℕ} (prime : q.Prime) (oq : Odd q) (ord : orderOf (2:ZMod q)=q-1)
    (ot : Odd t) (good : admissible residueBank ((4*q)%957600)=true) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) (4*q)).map (Int.castRingHom ℚ)) :=
  accepted_degree prime oq ord ot good
example {q : ℕ} (member : q ∈ examplePrimeParts) (k : ℕ) (_positive : 0<k) :
    let t:=2*((k+2)/2)+1
    t-k ≤ 4*q → (Irreducible ((jonesSumPolynomial (jonesConstant t) (4*q)).map
      (Int.castRingHom ℚ)) ↔ 4*q≠t) := fun _=>paper_degree_cases member k
#print axioms CunninghamChain.IsFirstKindChainOfLength
#print axioms CunninghamChain.IsSecondKindChainOfLength
#print axioms CunninghamChain.JonesDegreeTests.irreducible_iff_no_block_divisor
#print axioms CunninghamChain.JonesDegreeTests.parameter_relation
#print axioms CunninghamChain.JonesQuarticTest.Congruences
#print axioms CunninghamChain.JonesQuarticTest.Four
#print axioms CunninghamChain.JonesQuarticTest.accepted_degree
#print axioms CunninghamChain.JonesQuarticTest.admissible
#print axioms CunninghamChain.JonesQuarticTest.advance
#print axioms CunninghamChain.JonesQuarticTest.advance.eq_1
#print axioms CunninghamChain.JonesQuarticTest.all_degree_twelve
#print axioms CunninghamChain.JonesQuarticTest.all_degree_twelve._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.all_orbits
#print axioms CunninghamChain.JonesQuarticTest.certified_degrees
#print axioms CunninghamChain.JonesQuarticTest.clearAt
#print axioms CunninghamChain.JonesQuarticTest.clear_of_admissible
#print axioms CunninghamChain.JonesQuarticTest.covered
#print axioms CunninghamChain.JonesQuarticTest.degree_slice
#print axioms CunninghamChain.JonesQuarticTest.degree_twelve_clear
#print axioms CunninghamChain.JonesQuarticTest.degree_twelve_clear._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.digits
#print axioms CunninghamChain.JonesQuarticTest.digits._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.divides_common_power
#print axioms CunninghamChain.JonesQuarticTest.divides_small_period
#print axioms CunninghamChain.JonesQuarticTest.encode
#print axioms CunninghamChain.JonesQuarticTest.encode.eq_1
#print axioms CunninghamChain.JonesQuarticTest.encode_step
#print axioms CunninghamChain.JonesQuarticTest.encode_zero
#print axioms CunninghamChain.JonesQuarticTest.examplePrimeParts
#print axioms CunninghamChain.JonesQuarticTest.examples_valid
#print axioms CunninghamChain.JonesQuarticTest.examples_valid._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.excluded
#print axioms CunninghamChain.JonesQuarticTest.excluded._proof_1
#print axioms CunninghamChain.JonesQuarticTest.excluded._proof_2
#print axioms CunninghamChain.JonesQuarticTest.fromState
#print axioms CunninghamChain.JonesQuarticTest.fromState.eq_1
#print axioms CunninghamChain.JonesQuarticTest.geometric_remainder
#print axioms CunninghamChain.JonesQuarticTest.incompatible
#print axioms CunninghamChain.JonesQuarticTest.instFactPrimeOfNatNat_cunninghamJonesQuarticDegreeProgressions
#print axioms CunninghamChain.JonesQuarticTest.instFactPrimeOfNatNat_cunninghamJonesQuarticPeriodChecks
#print axioms CunninghamChain.JonesQuarticTest.instFactPrimeOfNatNat_cunninghamJonesQuarticResidueFamilies
#print axioms CunninghamChain.JonesQuarticTest.integerWalk
#print axioms CunninghamChain.JonesQuarticTest.integerWalk._f
#print axioms CunninghamChain.JonesQuarticTest.integerWalk._sunfold
#print axioms CunninghamChain.JonesQuarticTest.integerWalk._unsafe_rec
#print axioms CunninghamChain.JonesQuarticTest.integerWalk.eq_1
#print axioms CunninghamChain.JonesQuarticTest.integerWalk.eq_2
#print axioms CunninghamChain.JonesQuarticTest.integerWalk.eq_def
#print axioms CunninghamChain.JonesQuarticTest.integerWalk.match_1
#print axioms CunninghamChain.JonesQuarticTest.integer_walk_sound
#print axioms CunninghamChain.JonesQuarticTest.integer_walk_sound._simp_1_4
#print axioms CunninghamChain.JonesQuarticTest.no_quartic
#print axioms CunninghamChain.JonesQuarticTest.orbitPass
#print axioms CunninghamChain.JonesQuarticTest.orbitPass.eq_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_1_0
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_1_0._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_1_1._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_1_2._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_1_3._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_1_4._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_1_5._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_1_6._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_0
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_0._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_0._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_0._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_0._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_0._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_0._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_0._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_1._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_1._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_1._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_1._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_1._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_1._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_1._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_2._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_2._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_2._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_2._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_2._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_2._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_2._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_3._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_3._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_3._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_3._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_3._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_3._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_3._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_4._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_4._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_4._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_4._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_4._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_4._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_4._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_5._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_5._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_5._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_5._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_5._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_5._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_5._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_6._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_6._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_6._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_6._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_6._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_6._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_2_6._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_0
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_0._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_0._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_0._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_0._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_0._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_0._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_0._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_1._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_1._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_1._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_1._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_1._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_1._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_1._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_2._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_2._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_2._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_2._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_2._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_2._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_2._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_3._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_3._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_3._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_3._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_3._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_3._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_3._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_4._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_4._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_4._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_4._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_4._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_4._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_4._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_5._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_5._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_5._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_5._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_5._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_5._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_5._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_6._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_6._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_6._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_6._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_6._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_6._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_3_6._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_0
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_0._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_0._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_0._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_0._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_0._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_0._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_0._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_1._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_1._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_1._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_1._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_1._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_1._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_1._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_2._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_2._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_2._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_2._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_2._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_2._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_2._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_3._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_3._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_3._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_3._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_3._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_3._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_3._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_4._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_4._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_4._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_4._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_4._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_4._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_4._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_5._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_5._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_5._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_5._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_5._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_5._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_5._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_6._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_6._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_6._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_6._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_6._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_6._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_4_6._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_0
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_0._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_0._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_0._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_0._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_0._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_0._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_0._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_1._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_1._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_1._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_1._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_1._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_1._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_1._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_2._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_2._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_2._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_2._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_2._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_2._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_2._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_3._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_3._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_3._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_3._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_3._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_3._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_3._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_4._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_4._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_4._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_4._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_4._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_4._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_4._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_5._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_5._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_5._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_5._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_5._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_5._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_5._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_6._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_6._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_6._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_6._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_6._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_6._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_5_6._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_0
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_0._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_0._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_0._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_0._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_0._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_0._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_0._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_1._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_1._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_1._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_1._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_1._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_1._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_1._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_2._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_2._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_2._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_2._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_2._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_2._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_2._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_3._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_3._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_3._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_3._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_3._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_3._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_3._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_4._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_4._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_4._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_4._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_4._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_4._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_4._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_5._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_5._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_5._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_5._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_5._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_5._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_5._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_6._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_6._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_6._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_6._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_6._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_6._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orbit_digit_6_6._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orbit_excludes
#print axioms CunninghamChain.JonesQuarticTest.orderTest
#print axioms CunninghamChain.JonesQuarticTest.orderTest.eq_1
#print axioms CunninghamChain.JonesQuarticTest.orderTest_sound
#print axioms CunninghamChain.JonesQuarticTest.orderTest_sound._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.orderTest_sound._proof_1_5
#print axioms CunninghamChain.JonesQuarticTest.orderTest_sound._proof_1_6
#print axioms CunninghamChain.JonesQuarticTest.orderTest_sound._proof_1_7
#print axioms CunninghamChain.JonesQuarticTest.orderTest_sound._proof_1_8
#print axioms CunninghamChain.JonesQuarticTest.orderTest_sound._simp_1_2
#print axioms CunninghamChain.JonesQuarticTest.orderTest_sound._simp_1_3
#print axioms CunninghamChain.JonesQuarticTest.paper_degree_cases
#print axioms CunninghamChain.JonesQuarticTest.paper_degree_cases._proof_1_1
#print axioms CunninghamChain.JonesQuarticTest.parameter_seven
#print axioms CunninghamChain.JonesQuarticTest.periodHint
#print axioms CunninghamChain.JonesQuarticTest.periodHints
#print axioms CunninghamChain.JonesQuarticTest.periodic_sum_difference
#print axioms CunninghamChain.JonesQuarticTest.periodic_sum_difference_of_period
#print axioms CunninghamChain.JonesQuarticTest.power_period_multiple
#print axioms CunninghamChain.JonesQuarticTest.quartic
#print axioms CunninghamChain.JonesQuarticTest.quartic.eq_1
#print axioms CunninghamChain.JonesQuarticTest.quartic_divisor_remainder
#print axioms CunninghamChain.JonesQuarticTest.quartic_divisor_remainder._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.quartic_geometric_period
#print axioms CunninghamChain.JonesQuarticTest.quartic_geometric_period._proof_1_2
#print axioms CunninghamChain.JonesQuarticTest.quartic_geometric_period._proof_1_3
#print axioms CunninghamChain.JonesQuarticTest.quartic_geometric_period._simp_1_1
#print axioms CunninghamChain.JonesQuarticTest.remainderState
#print axioms CunninghamChain.JonesQuarticTest.remainderState._f
#print axioms CunninghamChain.JonesQuarticTest.remainderState._sunfold
#print axioms CunninghamChain.JonesQuarticTest.remainderState._unsafe_rec
#print axioms CunninghamChain.JonesQuarticTest.remainderState.eq_1
#print axioms CunninghamChain.JonesQuarticTest.remainderState.eq_2
#print axioms CunninghamChain.JonesQuarticTest.remainderState.eq_def
#print axioms CunninghamChain.JonesQuarticTest.remainderState.match_1
#print axioms CunninghamChain.JonesQuarticTest.residueBank
#print axioms CunninghamChain.JonesQuarticTest.state_iterates
#print axioms CunninghamChain.JonesQuarticTest.step
#print axioms CunninghamChain.JonesQuarticTest.step.eq_1
#print axioms CunninghamChain.JonesQuarticTest.uncovered_of_admissible
#print axioms CunninghamChain.JonesQuarticTest.walk
#print axioms CunninghamChain.JonesQuarticTest.walk._f
#print axioms CunninghamChain.JonesQuarticTest.walk._sunfold
#print axioms CunninghamChain.JonesQuarticTest.walk._unsafe_rec
#print axioms CunninghamChain.JonesQuarticTest.walk.eq_1
#print axioms CunninghamChain.JonesQuarticTest.walk.eq_2
#print axioms CunninghamChain.JonesQuarticTest.walk.eq_def
#print axioms CunninghamChain.JonesQuarticTest.walk.match_1
#print axioms CunninghamChain.JonesQuarticTest.walk_sound
#print axioms CunninghamChain.JonesQuarticTest.walk_sound._proof_1_4
#print axioms CunninghamChain.JonesQuarticTest.walk_sound._proof_1_5
#print axioms CunninghamChain.firstKindTerm
#print axioms CunninghamChain.jonesConstant
#print axioms CunninghamChain.jonesSumPolynomial
#print axioms CunninghamChain.secondKindTerm
-- private-axiom-report _private.CunninghamJonesQuarticHornerSieve.0.CunninghamChain.JonesQuarticTest.remainderState.match_1.eq_1
-- private-axiom-report _private.CunninghamJonesQuarticHornerSieve.0.CunninghamChain.JonesQuarticTest.remainderState.match_1.eq_2
-- private-axiom-report _private.CunninghamJonesQuarticHornerSieve.0.CunninghamChain.JonesQuarticTest.remainderState.match_1.splitter
-- private-axiom-report _private.CunninghamJonesQuarticOrbitArithmetic.0.CunninghamChain.JonesQuarticTest.walk.match_1.eq_1
-- private-axiom-report _private.CunninghamJonesQuarticOrbitArithmetic.0.CunninghamChain.JonesQuarticTest.walk.match_1.eq_2
-- private-axiom-report _private.CunninghamJonesQuarticOrbitArithmetic.0.CunninghamChain.JonesQuarticTest.walk.match_1.splitter
-- private-axiom-report _private.CunninghamJonesQuarticPackedStates.0.CunninghamChain.JonesQuarticTest.integerWalk.match_1.eq_1
-- private-axiom-report _private.CunninghamJonesQuarticPackedStates.0.CunninghamChain.JonesQuarticTest.integerWalk.match_1.eq_2
-- private-axiom-report _private.CunninghamJonesQuarticPackedStates.0.CunninghamChain.JonesQuarticTest.integerWalk.match_1.splitter

open Lean in
run_cmd do
  let env ← getEnv
  let targets : List String := ["_private.CunninghamJonesQuarticHornerSieve.0.CunninghamChain.JonesQuarticTest.remainderState.match_1.eq_1", "_private.CunninghamJonesQuarticHornerSieve.0.CunninghamChain.JonesQuarticTest.remainderState.match_1.eq_2", "_private.CunninghamJonesQuarticHornerSieve.0.CunninghamChain.JonesQuarticTest.remainderState.match_1.splitter", "_private.CunninghamJonesQuarticOrbitArithmetic.0.CunninghamChain.JonesQuarticTest.walk.match_1.eq_1", "_private.CunninghamJonesQuarticOrbitArithmetic.0.CunninghamChain.JonesQuarticTest.walk.match_1.eq_2", "_private.CunninghamJonesQuarticOrbitArithmetic.0.CunninghamChain.JonesQuarticTest.walk.match_1.splitter", "_private.CunninghamJonesQuarticPackedStates.0.CunninghamChain.JonesQuarticTest.integerWalk.match_1.eq_1", "_private.CunninghamJonesQuarticPackedStates.0.CunninghamChain.JonesQuarticTest.integerWalk.match_1.eq_2", "_private.CunninghamJonesQuarticPackedStates.0.CunninghamChain.JonesQuarticTest.integerWalk.match_1.splitter"]
  let mut names : Std.HashMap String Name := {}
  for modName in [`CunninghamJonesQuarticHornerSieve,`CunninghamJonesQuarticDegreeProgressions,`CunninghamJonesQuarticPeriodChecks,`CunninghamJonesQuarticResidueFamilies,`CunninghamJonesQuarticOrbitArithmetic,`CunninghamJonesQuarticPackedStates,`CunninghamJonesQuarticOrbitCertificates,`CunninghamJonesQuarticCertifiedCases,`CunninghamJonesQuarticOrbitDigit1,`CunninghamJonesQuarticOrbitDigit2,`CunninghamJonesQuarticOrbitDigit3,`CunninghamJonesQuarticOrbitDigit4,`CunninghamJonesQuarticOrbitDigit5,`CunninghamJonesQuarticOrbitDigit6,`CunninghamJonesQuarticOrbitCoverage] do
    let some idx := env.getModuleIdx? modName | throwError "missing module {modName}"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      names := names.insert n.toString n
  for target in targets do
    let some n := names[target]? | throwError "missing private declaration {target}"
    let axs ← collectAxioms n
    if axs.isEmpty then
      logInfo m!"'{target}' does not depend on any axioms"
    else
      let texts := String.intercalate ", " (axs.toList.map Name.toString)
      logInfo m!"'{target}' depends on axioms: [{texts}]"
