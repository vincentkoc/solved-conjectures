import CunninghamJonesCertifiedAllParameterDegrees
import Lean

/-! Compare the published polynomial range and the independent exact-length chain predicates. -/
set_option pp.fullNames true
open CunninghamChain CunninghamChain.JonesDegreeTests Polynomial Finset
open scoped Classical Polynomial

open Lean in
run_cmd do
  let env ← getEnv
  let modules : List Name := [`CunninghamJonesQuadraticRemainderTest,`CunninghamJonesPrimitiveOddBlock,`CunninghamJonesQuadraticResidueClasses,`CunninghamJonesUniversalQuadraticTest,`CunninghamJonesCofactorDegreeTest,`CunninghamJonesAllParameterDegreeSlices,`CunninghamJonesPrimitiveDegreeCount,`CunninghamJonesOddPrimeTestObstruction,`CunninghamJonesCertifiedAllParameterDegrees]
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
example {q : ℕ} (pr : q.Prime) (qo : Odd q) (o : orderOf (2:ZMod q)=q-1)
    (r : q%30∈([3,5,9,11,15,21,23,29]:List ℕ)) (k : ℕ) (_hk : 0<k) :
    let t := 2*((k+2)/2)+1
    t-k≤2*q → (Irreducible ((jonesSumPolynomial (jonesConstant t) (2*q)).map
      (Int.castRingHom ℚ)) ↔ 2*q≠t) := fun _ => published_degree_slice pr qo o r k
example {m q : ℕ} (m4 : m%4=2) (pr : q.Prime) (qo : Odd q)
    (o : orderOf (2:ZMod q)=q-1) (h : ℕ) :
    Irreducible ((jonesSumPolynomial m (2^h*q)).map (Int.castRingHom ℚ)) ↔
      ¬∃ A : ℤ[X],A.Monic ∧ A.natDegree=2^h ∧ A∣jonesSumPolynomial m (2^h*q) :=
  irreducible_iff_no_block_divisor m4 pr qo o h
example : certifiedDegrees.Nodup ∧ certifiedDegrees.length=202 ∧
    ∀ j∈certifiedDegrees,j<20000 := certified_degree_count
example {j t : ℕ} (hm : j∈certifiedDegrees) (odd : Odd t) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ)) :=
  certified_irreducible hm odd
example {M j : ℕ} (odd : Odd M) (three : 3∣j+1) (b : ℕ) :
    ∃ t : ℕ,b<t ∧ Odd t ∧ ∀ p : ℕ,p∣M →
      cyclotomic 3 (ZMod p)∣(jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom (ZMod p)) :=
  common_quadratic_reduction odd three b
#print axioms CunninghamChain.IsFirstKindChainOfLength
#print axioms CunninghamChain.IsSecondKindChainOfLength
#print axioms CunninghamChain.JonesDegreeTests.all_odd_parameters
#print axioms CunninghamChain.JonesDegreeTests.arbitrarily_late_unit_shift
#print axioms CunninghamChain.JonesDegreeTests.arbitrarily_late_unit_shift._proof_1_1
#print axioms CunninghamChain.JonesDegreeTests.arbitrarily_late_unit_shift._proof_1_2
#print axioms CunninghamChain.JonesDegreeTests.arbitrarily_late_unit_shift._proof_1_3
#print axioms CunninghamChain.JonesDegreeTests.binary_cyclotomic_irreducible
#print axioms CunninghamChain.JonesDegreeTests.binary_cyclotomic_irreducible._simp_1_1
#print axioms CunninghamChain.JonesDegreeTests.block_returns
#print axioms CunninghamChain.JonesDegreeTests.block_returns._proof_1_1
#print axioms CunninghamChain.JonesDegreeTests.certificates_valid
#print axioms CunninghamChain.JonesDegreeTests.certificates_valid._proof_1_1
#print axioms CunninghamChain.JonesDegreeTests.certifiedDegrees
#print axioms CunninghamChain.JonesDegreeTests.certified_degree_count
#print axioms CunninghamChain.JonesDegreeTests.certified_degree_count._proof_1_1
#print axioms CunninghamChain.JonesDegreeTests.certified_irreducible
#print axioms CunninghamChain.JonesDegreeTests.certified_irreducible._proof_1_1
#print axioms CunninghamChain.JonesDegreeTests.common_quadratic_reduction
#print axioms CunninghamChain.JonesDegreeTests.cyclotomic_power_in_binary
#print axioms CunninghamChain.JonesDegreeTests.degreeCertificates
#print axioms CunninghamChain.JonesDegreeTests.degree_residue_tests
#print axioms CunninghamChain.JonesDegreeTests.degree_residue_tests._proof_1_1
#print axioms CunninghamChain.JonesDegreeTests.geometricPair
#print axioms CunninghamChain.JonesDegreeTests.geometricPair._f
#print axioms CunninghamChain.JonesDegreeTests.geometricPair._sunfold
#print axioms CunninghamChain.JonesDegreeTests.geometricPair._unsafe_rec
#print axioms CunninghamChain.JonesDegreeTests.geometricPair.eq_1
#print axioms CunninghamChain.JonesDegreeTests.geometricPair.eq_2
#print axioms CunninghamChain.JonesDegreeTests.geometricPair.eq_def
#print axioms CunninghamChain.JonesDegreeTests.geometricPair.match_1
#print axioms CunninghamChain.JonesDegreeTests.geometric_period
#print axioms CunninghamChain.JonesDegreeTests.geometric_remainder
#print axioms CunninghamChain.JonesDegreeTests.goodResidue
#print axioms CunninghamChain.JonesDegreeTests.instDecidableGoodResidue
#print axioms CunninghamChain.JonesDegreeTests.irreducible_iff_no_block_divisor
#print axioms CunninghamChain.JonesDegreeTests.irreducible_iff_no_block_divisor._proof_1_1
#print axioms CunninghamChain.JonesDegreeTests.irreducible_iff_no_block_divisor._proof_1_2
#print axioms CunninghamChain.JonesDegreeTests.irreducible_iff_no_block_divisor._proof_1_3
#print axioms CunninghamChain.JonesDegreeTests.jones_no_quadratic
#print axioms CunninghamChain.JonesDegreeTests.modPower
#print axioms CunninghamChain.JonesDegreeTests.modPower._f
#print axioms CunninghamChain.JonesDegreeTests.modPower._sunfold
#print axioms CunninghamChain.JonesDegreeTests.modPower._unsafe_rec
#print axioms CunninghamChain.JonesDegreeTests.modPower.eq_1
#print axioms CunninghamChain.JonesDegreeTests.modPower.eq_2
#print axioms CunninghamChain.JonesDegreeTests.modPower.eq_def
#print axioms CunninghamChain.JonesDegreeTests.modPower.match_1
#print axioms CunninghamChain.JonesDegreeTests.modPower_correct
#print axioms CunninghamChain.JonesDegreeTests.modPower_correct._proof_1_4
#print axioms CunninghamChain.JonesDegreeTests.modPower_correct._proof_1_6
#print axioms CunninghamChain.JonesDegreeTests.modPower_correct._proof_1_8
#print axioms CunninghamChain.JonesDegreeTests.modPower_correct._simp_1_5
#print axioms CunninghamChain.JonesDegreeTests.modPower_correct._simp_1_7
#print axioms CunninghamChain.JonesDegreeTests.no_quadratic_pair
#print axioms CunninghamChain.JonesDegreeTests.no_quadratic_pair._proof_1_1
#print axioms CunninghamChain.JonesDegreeTests.one_small_degree
#print axioms CunninghamChain.JonesDegreeTests.one_small_degree._proof_1_1
#print axioms CunninghamChain.JonesDegreeTests.one_small_degree._proof_1_2
#print axioms CunninghamChain.JonesDegreeTests.one_small_degree._proof_1_3
#print axioms CunninghamChain.JonesDegreeTests.parameter_five
#print axioms CunninghamChain.JonesDegreeTests.parameter_five._proof_1_1
#print axioms CunninghamChain.JonesDegreeTests.parameter_five._proof_1_2
#print axioms CunninghamChain.JonesDegreeTests.parameter_four
#print axioms CunninghamChain.JonesDegreeTests.parameter_four._proof_1_1
#print axioms CunninghamChain.JonesDegreeTests.parameter_four._proof_1_2
#print axioms CunninghamChain.JonesDegreeTests.parameter_relation
#print axioms CunninghamChain.JonesDegreeTests.parameter_relation._proof_1_1
#print axioms CunninghamChain.JonesDegreeTests.prime_power_on_one_side
#print axioms CunninghamChain.JonesDegreeTests.published_degree_slice
#print axioms CunninghamChain.JonesDegreeTests.published_degree_slice._proof_1_1
#print axioms CunninghamChain.JonesDegreeTests.quadratic
#print axioms CunninghamChain.JonesDegreeTests.quadratic.eq_1
#print axioms CunninghamChain.JonesDegreeTests.quadratic_divisor_pair
#print axioms CunninghamChain.JonesDegreeTests.quadratic_divisor_pair._proof_1_2
#print axioms CunninghamChain.JonesDegreeTests.quadratic_remainder
#print axioms CunninghamChain.JonesDegreeTests.remainderPair
#print axioms CunninghamChain.JonesDegreeTests.remainderPair.eq_1
#print axioms CunninghamChain.JonesDegreeTests.rowCheck
#print axioms CunninghamChain.JonesDegreeTests.rowCheck.eq_1
#print axioms CunninghamChain.JonesDegreeTests.rowCheck_sound
#print axioms CunninghamChain.JonesDegreeTests.rowCheck_sound._proof_1_3
#print axioms CunninghamChain.JonesDegreeTests.rowCheck_sound._proof_1_4
#print axioms CunninghamChain.JonesDegreeTests.rowCheck_sound._simp_1_2
#print axioms CunninghamChain.JonesDegreeTests.smallPrime
#print axioms CunninghamChain.JonesDegreeTests.smallPrime.eq_1
#print axioms CunninghamChain.JonesDegreeTests.smallPrime_sound
#print axioms CunninghamChain.JonesDegreeTests.smallPrime_sound._proof_1_4
#print axioms CunninghamChain.JonesDegreeTests.smallPrime_sound._simp_1_2
#print axioms CunninghamChain.JonesDegreeTests.smallPrime_sound._simp_1_3
#print axioms CunninghamChain.JonesFactorCounting.finite_factor_reductions_coprime
#print axioms CunninghamChain.firstKindTerm
#print axioms CunninghamChain.jonesConstant
#print axioms CunninghamChain.jonesSumPolynomial
#print axioms CunninghamChain.jones_dyadic_factor_degree
#print axioms CunninghamChain.secondKindTerm
#print axioms Polynomial.cyclotomic_dvd_geom_sum_of_dvd
#print axioms Polynomial.irreducible_of_dvd_cyclotomic_of_natDegree
-- private-axiom-report _private.CunninghamJonesPrimitiveDegreeCount.0.CunninghamChain.JonesDegreeTests.modPower.match_1.eq_1
-- private-axiom-report _private.CunninghamJonesPrimitiveDegreeCount.0.CunninghamChain.JonesDegreeTests.modPower.match_1.eq_2
-- private-axiom-report _private.CunninghamJonesPrimitiveDegreeCount.0.CunninghamChain.JonesDegreeTests.modPower.match_1.splitter
-- private-axiom-report _private.CunninghamJonesQuadraticRemainderTest.0.CunninghamChain.JonesDegreeTests.geometricPair.match_1.eq_1
-- private-axiom-report _private.CunninghamJonesQuadraticRemainderTest.0.CunninghamChain.JonesDegreeTests.geometricPair.match_1.eq_2
-- private-axiom-report _private.CunninghamJonesQuadraticRemainderTest.0.CunninghamChain.JonesDegreeTests.geometricPair.match_1.splitter
open Lean in
run_cmd do
  let env ← getEnv
  let targets : List String := ["_private.CunninghamJonesPrimitiveDegreeCount.0.CunninghamChain.JonesDegreeTests.modPower.match_1.eq_1", "_private.CunninghamJonesPrimitiveDegreeCount.0.CunninghamChain.JonesDegreeTests.modPower.match_1.eq_2", "_private.CunninghamJonesPrimitiveDegreeCount.0.CunninghamChain.JonesDegreeTests.modPower.match_1.splitter", "_private.CunninghamJonesQuadraticRemainderTest.0.CunninghamChain.JonesDegreeTests.geometricPair.match_1.eq_1", "_private.CunninghamJonesQuadraticRemainderTest.0.CunninghamChain.JonesDegreeTests.geometricPair.match_1.eq_2", "_private.CunninghamJonesQuadraticRemainderTest.0.CunninghamChain.JonesDegreeTests.geometricPair.match_1.splitter"]
  for target in targets do
    let some (n, _) := env.constants.toList.find? (fun (n, _) => n.toString == target)
      | throwError "missing private declaration {target}"
    let axioms ← collectAxioms n
    if axioms.isEmpty then
      logInfo m!"'{target}' does not depend on any axioms"
    else
      let names := String.intercalate ", " (axioms.toList.map Name.toString)
      logInfo m!"'{target}' depends on axioms: [{names}]"
