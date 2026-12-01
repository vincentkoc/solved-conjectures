import CunninghamJonesDegreeTwentySix
import Lean

/-! Compare Jones’s published degree range and the two canonical integer chain questions. -/
set_option pp.fullNames true
open CunninghamChain CunninghamChain.JonesQuadraticTrace Polynomial Finset
open scoped Classical Polynomial

open Lean in
run_cmd do
  let env ← getEnv
  let modules : List Name := [`CunninghamJonesIntegralQuadraticHorner,`CunninghamJonesQuadraticRootTrace,`CunninghamJonesSquareRootTwentysix,`CunninghamJonesTraceBezoutTwentysix,`CunninghamJonesQuadraticConjugateWitness,`CunninghamJonesDegreeTwentySixBound,`CunninghamJonesDegreeTwentySixResidues,`CunninghamJonesDegreeTwentySixParameterSieve,`CunninghamJonesDegreeTwentySix]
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

example (k : ℕ) (_hk : 0 < k) :
    let t := 2*((k+2)/2)+1
    t-k ≤ 26 → (Irreducible ((jonesSumPolynomial (jonesConstant t) 26).map
      (Int.castRingHom ℚ)) ↔ 26≠t) := fun _ => paper_degree_twenty_six k
example {t : ℕ} (odd : Odd t) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) 26).map (Int.castRingHom ℚ)) :=
  all_parameters odd
example {m : ℕ} (hm : 2 ≤ m) {A : ℤ[X]} (h : A.Monic) (d : A.natDegree=2)
    (v : A ∣ jonesSumPolynomial m 26) : m ≤ 26*bezoutConstant^13 := trace_cutoff hm h d v
#print axioms CunninghamChain.IsFirstKindChainOfLength
#print axioms CunninghamChain.IsSecondKindChainOfLength
#print axioms CunninghamChain.JonesDegreeTests.irreducible_iff_no_block_divisor
#print axioms CunninghamChain.JonesDegreeTests.parameter_relation
#print axioms CunninghamChain.JonesDegreeTests.quadratic_divisor_pair
#print axioms CunninghamChain.JonesQuadraticTrace.absent_below_bound
#print axioms CunninghamChain.JonesQuadraticTrace.absent_below_bound._proof_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.all_parameters
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_13
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_13._proof_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_17
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_17._proof_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_19
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_19._proof_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_23
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_23._proof_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_29
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_29._proof_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_31
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_31._proof_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_37
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_37._proof_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_43
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_43._proof_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_47
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_47._proof_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_53
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_53._proof_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_59
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_59._proof_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_7
#print axioms CunninghamChain.JonesQuadraticTrace.allowed_7._proof_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.allows
#print axioms CunninghamChain.JonesQuadraticTrace.allows.eq_1
#print axioms CunninghamChain.JonesQuadraticTrace.allows_constant
#print axioms CunninghamChain.JonesQuadraticTrace.bezoutConstant
#print axioms CunninghamChain.JonesQuadraticTrace.bezoutConstant.eq_1
#print axioms CunninghamChain.JonesQuadraticTrace.bezout_certificate
#print axioms CunninghamChain.JonesQuadraticTrace.bounded_from_trace
#print axioms CunninghamChain.JonesQuadraticTrace.error_bound
#print axioms CunninghamChain.JonesQuadraticTrace.finite_coverage
#print axioms CunninghamChain.JonesQuadraticTrace.finite_coverage._proof_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.first_zero
#print axioms CunninghamChain.JonesQuadraticTrace.force_trace
#print axioms CunninghamChain.JonesQuadraticTrace.force_trace._proof_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.geometricMultiplier
#print axioms CunninghamChain.JonesQuadraticTrace.geometricMultiplier.eq_1
#print axioms CunninghamChain.JonesQuadraticTrace.lengthBound
#print axioms CunninghamChain.JonesQuadraticTrace.lengthBound._f
#print axioms CunninghamChain.JonesQuadraticTrace.lengthBound._sunfold
#print axioms CunninghamChain.JonesQuadraticTrace.lengthBound._unsafe_rec
#print axioms CunninghamChain.JonesQuadraticTrace.lengthBound.eq_1
#print axioms CunninghamChain.JonesQuadraticTrace.lengthBound.eq_2
#print axioms CunninghamChain.JonesQuadraticTrace.lengthBound.eq_def
#print axioms CunninghamChain.JonesQuadraticTrace.lengthBound.match_1
#print axioms CunninghamChain.JonesQuadraticTrace.linear_zero
#print axioms CunninghamChain.JonesQuadraticTrace.map_pair
#print axioms CunninghamChain.JonesQuadraticTrace.norm_bounds
#print axioms CunninghamChain.JonesQuadraticTrace.norm_bounds._proof_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.norm_value
#print axioms CunninghamChain.JonesQuadraticTrace.ones_value
#print axioms CunninghamChain.JonesQuadraticTrace.order_thirteen
#print axioms CunninghamChain.JonesQuadraticTrace.pair
#print axioms CunninghamChain.JonesQuadraticTrace.pair._f
#print axioms CunninghamChain.JonesQuadraticTrace.pair._sunfold
#print axioms CunninghamChain.JonesQuadraticTrace.pair._unsafe_rec
#print axioms CunninghamChain.JonesQuadraticTrace.pair.eq_1
#print axioms CunninghamChain.JonesQuadraticTrace.pair.eq_2
#print axioms CunninghamChain.JonesQuadraticTrace.pair.eq_def
#print axioms CunninghamChain.JonesQuadraticTrace.paper_degree_twenty_six
#print axioms CunninghamChain.JonesQuadraticTrace.paper_degree_twenty_six._proof_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.parameter_cutoff
#print axioms CunninghamChain.JonesQuadraticTrace.parameter_cutoff._proof_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.parameter_cutoff._proof_1_2
#print axioms CunninghamChain.JonesQuadraticTrace.parameter_cutoff._proof_1_3
#print axioms CunninghamChain.JonesQuadraticTrace.passes
#print axioms CunninghamChain.JonesQuadraticTrace.passes.eq_1
#print axioms CunninghamChain.JonesQuadraticTrace.passes_of_factor
#print axioms CunninghamChain.JonesQuadraticTrace.quadratic_height
#print axioms CunninghamChain.JonesQuadraticTrace.real_positive_sum
#print axioms CunninghamChain.JonesQuadraticTrace.root_data
#print axioms CunninghamChain.JonesQuadraticTrace.root_data._proof_1_2
#print axioms CunninghamChain.JonesQuadraticTrace.root_data._simp_1_1
#print axioms CunninghamChain.JonesQuadraticTrace.squareError
#print axioms CunninghamChain.JonesQuadraticTrace.squareError.eq_1
#print axioms CunninghamChain.JonesQuadraticTrace.squarePart
#print axioms CunninghamChain.JonesQuadraticTrace.squarePart.eq_1
#print axioms CunninghamChain.JonesQuadraticTrace.square_certificate
#print axioms CunninghamChain.JonesQuadraticTrace.square_error
#print axioms CunninghamChain.JonesQuadraticTrace.tests
#print axioms CunninghamChain.JonesQuadraticTrace.tests.eq_1
#print axioms CunninghamChain.JonesQuadraticTrace.trace
#print axioms CunninghamChain.JonesQuadraticTrace.trace.eq_1
#print axioms CunninghamChain.JonesQuadraticTrace.traceMultiplier
#print axioms CunninghamChain.JonesQuadraticTrace.traceMultiplier.eq_1
#print axioms CunninghamChain.JonesQuadraticTrace.trace_cutoff
#print axioms CunninghamChain.JonesQuadraticTrace.trace_mod
#print axioms CunninghamChain.JonesQuadraticTrace.trace_re
#print axioms CunninghamChain.JonesQuadraticTrace.value
#print axioms CunninghamChain.JonesQuadraticTrace.value._f
#print axioms CunninghamChain.JonesQuadraticTrace.value._sunfold
#print axioms CunninghamChain.JonesQuadraticTrace.value._unsafe_rec
#print axioms CunninghamChain.JonesQuadraticTrace.value.eq_1
#print axioms CunninghamChain.JonesQuadraticTrace.value.eq_2
#print axioms CunninghamChain.JonesQuadraticTrace.value.eq_def
#print axioms CunninghamChain.JonesQuadraticTrace.value.match_1
#print axioms CunninghamChain.JonesQuadraticTrace.value_pair
#print axioms CunninghamChain.JonesQuadraticTrace.zero_eval
#print axioms CunninghamChain.JonesQuadraticTrace.zero_linear
#print axioms CunninghamChain.firstKindTerm
#print axioms CunninghamChain.jonesConstant
#print axioms CunninghamChain.jonesSumPolynomial
#print axioms CunninghamChain.secondKindTerm
-- private-axiom-report _private.CunninghamJonesIntegralQuadraticHorner.0.CunninghamChain.JonesQuadraticTrace.value.match_1.eq_1
-- private-axiom-report _private.CunninghamJonesIntegralQuadraticHorner.0.CunninghamChain.JonesQuadraticTrace.value.match_1.eq_2
-- private-axiom-report _private.CunninghamJonesIntegralQuadraticHorner.0.CunninghamChain.JonesQuadraticTrace.value.match_1.splitter
-- private-axiom-report _private.CunninghamJonesSquareRootTwentysix.0.CunninghamChain.JonesQuadraticTrace.lengthBound.match_1.eq_1
-- private-axiom-report _private.CunninghamJonesSquareRootTwentysix.0.CunninghamChain.JonesQuadraticTrace.lengthBound.match_1.eq_2
-- private-axiom-report _private.CunninghamJonesSquareRootTwentysix.0.CunninghamChain.JonesQuadraticTrace.lengthBound.match_1.splitter
open Lean in
run_cmd do
  let env ← getEnv
  let targets : List String := ["_private.CunninghamJonesIntegralQuadraticHorner.0.CunninghamChain.JonesQuadraticTrace.value.match_1.eq_1", "_private.CunninghamJonesIntegralQuadraticHorner.0.CunninghamChain.JonesQuadraticTrace.value.match_1.eq_2", "_private.CunninghamJonesIntegralQuadraticHorner.0.CunninghamChain.JonesQuadraticTrace.value.match_1.splitter", "_private.CunninghamJonesSquareRootTwentysix.0.CunninghamChain.JonesQuadraticTrace.lengthBound.match_1.eq_1", "_private.CunninghamJonesSquareRootTwentysix.0.CunninghamChain.JonesQuadraticTrace.lengthBound.match_1.eq_2", "_private.CunninghamJonesSquareRootTwentysix.0.CunninghamChain.JonesQuadraticTrace.lengthBound.match_1.splitter"]
  for target in targets do
    let some (n, _) := env.constants.toList.find? (fun (n, _) => n.toString == target)
      | throwError "missing private declaration {target}"
    let axioms ← collectAxioms n
    if axioms.isEmpty then
      logInfo m!"'{target}' does not depend on any axioms"
    else
      let names := String.intercalate ", " (axioms.toList.map Name.toString)
      logInfo m!"'{target}' depends on axioms: [{names}]"
