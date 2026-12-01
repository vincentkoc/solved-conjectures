import CunninghamJonesRungeConjecture
import Lean

/-! Compare the effective even-degree reduction with the published question and canonical integer chains. -/
set_option pp.fullNames true
open CunninghamChain CunninghamChain.JonesRunge Polynomial Finset
open scoped Classical Polynomial

open Lean in
run_cmd do
  let env ← getEnv
  let modules : List Name := [`CunninghamJonesRungePolynomials,`CunninghamJonesRungeErrorDegree,`CunninghamJonesRungeTraceHalves,`CunninghamJonesRungeCoprime,`CunninghamJonesRungeIntegralValues,`CunninghamJonesRungeConjugate,`CunninghamJonesRungeTraceSize,`CunninghamJonesRungeDivisibility,`CunninghamJonesRungeBound,`CunninghamJonesRungeConjecture]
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

example {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) {A : ℤ[X]}
    (mon : A.Monic) (deg : A.natDegree=2) (dv : A ∣ jonesSumPolynomial m (2*q)) :
    m ≤ constantBound q := quadratic_constant_bound hq hm mon deg dv
example {q t : ℕ} (prime : q.Prime) (oq : Odd q) (ord : orderOf (2:ZMod q)=q-1)
    (ot : Odd t) (ht : parameterBound q<t) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) (2*q)).map (Int.castRingHom ℚ)) :=
  late_irreducible prime oq ord ot ht
example {q : ℕ} (prime : q.Prime) (oq : Odd q) (ord : orderOf (2:ZMod q)=q-1) :
    (∀ k : ℕ, 0<k → let t:=2*((k+2)/2)+1
      t-k ≤ 2*q → (Irreducible ((jonesSumPolynomial (jonesConstant t) (2*q)).map
        (Int.castRingHom ℚ)) ↔ 2*q≠t)) ↔
    (∀ k : ℕ, 0<k → let t:=2*((k+2)/2)+1
      t ≤ parameterBound q → t-k ≤ 2*q →
        (Irreducible ((jonesSumPolynomial (jonesConstant t) (2*q)).map
        (Int.castRingHom ℚ)) ↔ 2*q≠t)) := paper_range_iff_finite prime oq ord
#print axioms CunninghamChain.IsFirstKindChainOfLength
#print axioms CunninghamChain.IsSecondKindChainOfLength
#print axioms CunninghamChain.JonesDegreeTests.irreducible_iff_no_block_divisor
#print axioms CunninghamChain.JonesDegreeTests.parameter_relation
#print axioms CunninghamChain.JonesDegreeTests.quadratic_divisor_pair
#print axioms CunninghamChain.JonesRunge.alternating
#print axioms CunninghamChain.JonesRunge.coefficients
#print axioms CunninghamChain.JonesRunge.coefficients.eq_1
#print axioms CunninghamChain.JonesRunge.congruence_bound
#print axioms CunninghamChain.JonesRunge.congruence_bound._proof_1_1
#print axioms CunninghamChain.JonesRunge.constantBound
#print axioms CunninghamChain.JonesRunge.constant_truncation
#print axioms CunninghamChain.JonesRunge.corrected_degree
#print axioms CunninghamChain.JonesRunge.differential
#print axioms CunninghamChain.JonesRunge.digits
#print axioms CunninghamChain.JonesRunge.digits._f
#print axioms CunninghamChain.JonesRunge.digits._sunfold
#print axioms CunninghamChain.JonesRunge.digits._unsafe_rec
#print axioms CunninghamChain.JonesRunge.digits.eq_1
#print axioms CunninghamChain.JonesRunge.digits.eq_2
#print axioms CunninghamChain.JonesRunge.digits.eq_def
#print axioms CunninghamChain.JonesRunge.digits.match_1
#print axioms CunninghamChain.JonesRunge.digits_length
#print axioms CunninghamChain.JonesRunge.digits_value
#print axioms CunninghamChain.JonesRunge.evenSum
#print axioms CunninghamChain.JonesRunge.evenSum._f
#print axioms CunninghamChain.JonesRunge.evenSum._sunfold
#print axioms CunninghamChain.JonesRunge.evenSum.eq_1
#print axioms CunninghamChain.JonesRunge.evenSum.eq_2
#print axioms CunninghamChain.JonesRunge.evenSum.eq_def
#print axioms CunninghamChain.JonesRunge.evenSum.match_1
#print axioms CunninghamChain.JonesRunge.evenSum_at_one
#print axioms CunninghamChain.JonesRunge.evenSum_top
#print axioms CunninghamChain.JonesRunge.evenSum_top._proof_1_4
#print axioms CunninghamChain.JonesRunge.evenSum_top._proof_1_5
#print axioms CunninghamChain.JonesRunge.even_root_data
#print axioms CunninghamChain.JonesRunge.even_root_data._proof_1_2
#print axioms CunninghamChain.JonesRunge.even_root_data._simp_1_1
#print axioms CunninghamChain.JonesRunge.fixed_degree_iff_finite
#print axioms CunninghamChain.JonesRunge.force_vanishing
#print axioms CunninghamChain.JonesRunge.force_vanishing._proof_1_1
#print axioms CunninghamChain.JonesRunge.force_vanishing._proof_1_2
#print axioms CunninghamChain.JonesRunge.geometric_linear_zero
#print axioms CunninghamChain.JonesRunge.half
#print axioms CunninghamChain.JonesRunge.half.eq_1
#print axioms CunninghamChain.JonesRunge.half_at_neg_one
#print axioms CunninghamChain.JonesRunge.half_at_neg_one._proof_1_1
#print axioms CunninghamChain.JonesRunge.half_at_neg_one._proof_1_2
#print axioms CunninghamChain.JonesRunge.half_at_neg_one._proof_1_3
#print axioms CunninghamChain.JonesRunge.half_at_neg_one._proof_1_4
#print axioms CunninghamChain.JonesRunge.half_at_neg_one._proof_1_5
#print axioms CunninghamChain.JonesRunge.half_mod_two
#print axioms CunninghamChain.JonesRunge.height_at_root
#print axioms CunninghamChain.JonesRunge.height_at_root._proof_1_1
#print axioms CunninghamChain.JonesRunge.late_irreducible
#print axioms CunninghamChain.JonesRunge.late_irreducible._proof_1_1
#print axioms CunninghamChain.JonesRunge.late_irreducible._proof_1_2
#print axioms CunninghamChain.JonesRunge.normBound
#print axioms CunninghamChain.JonesRunge.numerator
#print axioms CunninghamChain.JonesRunge.numerator_derivative
#print axioms CunninghamChain.JonesRunge.numerator_gap
#print axioms CunninghamChain.JonesRunge.numerator_gap._proof_1_1
#print axioms CunninghamChain.JonesRunge.numerator_gap._proof_1_2
#print axioms CunninghamChain.JonesRunge.numerator_top
#print axioms CunninghamChain.JonesRunge.numerator_top._proof_1_1
#print axioms CunninghamChain.JonesRunge.obstruction
#print axioms CunninghamChain.JonesRunge.obstruction_ne_zero
#print axioms CunninghamChain.JonesRunge.obstruction_ne_zero._proof_1_1
#print axioms CunninghamChain.JonesRunge.oddProduct
#print axioms CunninghamChain.JonesRunge.oddProduct._f
#print axioms CunninghamChain.JonesRunge.oddProduct._sunfold
#print axioms CunninghamChain.JonesRunge.oddProduct._unsafe_rec
#print axioms CunninghamChain.JonesRunge.oddProduct.eq_1
#print axioms CunninghamChain.JonesRunge.oddProduct.eq_2
#print axioms CunninghamChain.JonesRunge.oddProduct.eq_def
#print axioms CunninghamChain.JonesRunge.oddProduct.match_1
#print axioms CunninghamChain.JonesRunge.oddProduct_mod_two
#print axioms CunninghamChain.JonesRunge.oddProduct_pos
#print axioms CunninghamChain.JonesRunge.odd_resultant
#print axioms CunninghamChain.JonesRunge.odd_resultant._proof_1_2
#print axioms CunninghamChain.JonesRunge.odd_resultant._simp_1_1
#print axioms CunninghamChain.JonesRunge.ones_size
#print axioms CunninghamChain.JonesRunge.paired_sum
#print axioms CunninghamChain.JonesRunge.paired_sum._proof_1_4
#print axioms CunninghamChain.JonesRunge.paper_range_iff_finite
#print axioms CunninghamChain.JonesRunge.paper_range_iff_finite._proof_1_1
#print axioms CunninghamChain.JonesRunge.parameterBound
#print axioms CunninghamChain.JonesRunge.quadratic_constant_bound
#print axioms CunninghamChain.JonesRunge.quadratic_constant_bound._proof_1_1
#print axioms CunninghamChain.JonesRunge.quadratic_constant_bound._proof_1_2
#print axioms CunninghamChain.JonesRunge.residual
#print axioms CunninghamChain.JonesRunge.residual.eq_1
#print axioms CunninghamChain.JonesRunge.residual_bound
#print axioms CunninghamChain.JonesRunge.residual_bound._proof_1_2
#print axioms CunninghamChain.JonesRunge.residual_bound._proof_1_3
#print axioms CunninghamChain.JonesRunge.residual_degree
#print axioms CunninghamChain.JonesRunge.residual_degree._proof_1_1
#print axioms CunninghamChain.JonesRunge.residual_degree._proof_1_2
#print axioms CunninghamChain.JonesRunge.residual_identity
#print axioms CunninghamChain.JonesRunge.scale
#print axioms CunninghamChain.JonesRunge.scale._f
#print axioms CunninghamChain.JonesRunge.scale._sunfold
#print axioms CunninghamChain.JonesRunge.scale._unsafe_rec
#print axioms CunninghamChain.JonesRunge.scale.eq_1
#print axioms CunninghamChain.JonesRunge.scale.eq_2
#print axioms CunninghamChain.JonesRunge.scale.eq_def
#print axioms CunninghamChain.JonesRunge.scale_pos
#print axioms CunninghamChain.JonesRunge.size_bounds
#print axioms CunninghamChain.JonesRunge.size_bounds._proof_1_1
#print axioms CunninghamChain.JonesRunge.switch_negative
#print axioms CunninghamChain.JonesRunge.switch_positive
#print axioms CunninghamChain.JonesRunge.truncation
#print axioms CunninghamChain.JonesRunge.truncation._f
#print axioms CunninghamChain.JonesRunge.truncation._sunfold
#print axioms CunninghamChain.JonesRunge.truncation.eq_1
#print axioms CunninghamChain.JonesRunge.truncation.eq_2
#print axioms CunninghamChain.JonesRunge.truncation.eq_def
#print axioms CunninghamChain.JonesRunge.truncation_head
#print axioms CunninghamChain.JonesRunge.truncation_mod_two
#print axioms CunninghamChain.JonesRunge.truncation_top
#print axioms CunninghamChain.JonesRunge.truncation_top._proof_1_7
#print axioms CunninghamChain.JonesRunge.truncation_top._proof_1_8
#print axioms CunninghamChain.JonesRunge.twice_half
#print axioms CunninghamChain.JonesRunge.value_coefficients
#print axioms CunninghamChain.firstKindTerm
#print axioms CunninghamChain.jonesConstant
#print axioms CunninghamChain.jonesSumPolynomial
#print axioms CunninghamChain.secondKindTerm
-- private-axiom-report _private.CunninghamJonesRungeCoprime.0.CunninghamChain.JonesRunge.evenSum.match_1.eq_1
-- private-axiom-report _private.CunninghamJonesRungeCoprime.0.CunninghamChain.JonesRunge.evenSum.match_1.eq_2
-- private-axiom-report _private.CunninghamJonesRungeCoprime.0.CunninghamChain.JonesRunge.evenSum.match_1.splitter
-- private-axiom-report _private.CunninghamJonesRungeIntegralValues.0.CunninghamChain.JonesRunge.digits.match_1.eq_1
-- private-axiom-report _private.CunninghamJonesRungeIntegralValues.0.CunninghamChain.JonesRunge.digits.match_1.eq_2
-- private-axiom-report _private.CunninghamJonesRungeIntegralValues.0.CunninghamChain.JonesRunge.digits.match_1.splitter
-- private-axiom-report _private.CunninghamJonesRungePolynomials.0.CunninghamChain.JonesRunge.oddProduct.match_1.eq_1
-- private-axiom-report _private.CunninghamJonesRungePolynomials.0.CunninghamChain.JonesRunge.oddProduct.match_1.eq_2
-- private-axiom-report _private.CunninghamJonesRungePolynomials.0.CunninghamChain.JonesRunge.oddProduct.match_1.splitter
open Lean in
run_cmd do
  let env ← getEnv
  let targets : List String := ["_private.CunninghamJonesRungeCoprime.0.CunninghamChain.JonesRunge.evenSum.match_1.eq_1", "_private.CunninghamJonesRungeCoprime.0.CunninghamChain.JonesRunge.evenSum.match_1.eq_2", "_private.CunninghamJonesRungeCoprime.0.CunninghamChain.JonesRunge.evenSum.match_1.splitter", "_private.CunninghamJonesRungeIntegralValues.0.CunninghamChain.JonesRunge.digits.match_1.eq_1", "_private.CunninghamJonesRungeIntegralValues.0.CunninghamChain.JonesRunge.digits.match_1.eq_2", "_private.CunninghamJonesRungeIntegralValues.0.CunninghamChain.JonesRunge.digits.match_1.splitter", "_private.CunninghamJonesRungePolynomials.0.CunninghamChain.JonesRunge.oddProduct.match_1.eq_1", "_private.CunninghamJonesRungePolynomials.0.CunninghamChain.JonesRunge.oddProduct.match_1.eq_2", "_private.CunninghamJonesRungePolynomials.0.CunninghamChain.JonesRunge.oddProduct.match_1.splitter"]
  for target in targets do
    let some (n, _) := env.constants.toList.find? (fun (n, _) => n.toString == target)
      | throwError "missing private declaration {target}"
    let axioms ← collectAxioms n
    if axioms.isEmpty then
      logInfo m!"'{target}' does not depend on any axioms"
    else
      let names := String.intercalate ", " (axioms.toList.map Name.toString)
      logInfo m!"'{target}' depends on axioms: [{names}]"
