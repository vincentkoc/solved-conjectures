import CunninghamJonesFixedDegreeUnitBound
import Lean

/-! Compare the paper statement, S-unit system, parameter test, counting input and pinned chain predicates. -/
set_option pp.fullNames true
open CunninghamChain CunninghamChain.JonesUnitEquations Polynomial Finset NumberField
open Filter
open scoped Classical Polynomial

open Lean in
run_cmd do
  let env ← getEnv
  let modules : List Name := [`CunninghamJonesEisensteinUnitFibre,`CunninghamJonesUnitFibreRecovery,`CunninghamJonesFibreFactorProduct,`CunninghamJonesFactorParameterRecovery,`CunninghamJonesNondegenerateFactorUnits,`CunninghamJonesPrimeSupportUnits,`CunninghamJonesUnitInterpolationNodes,`CunninghamJonesUnitSolutionTuples,`CunninghamJonesUnitFactorExtraction,`CunninghamJonesUnitParameterDecoder,`CunninghamJonesDecodedUnitEquations,`CunninghamJonesPaperUnitReduction,`CunninghamJonesUnitFinitePlaces,`CunninghamJonesUnitPlaceBudget,`CunninghamJonesUnitEquationCounts,`CunninghamJonesOrdinaryUnitEquation,`CunninghamJonesFixedDegreeUnitBound]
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

example (k : ℕ) : parameter k = 2*((k+2)/2)+1 := rfl
example (t : ℕ) : jonesConstant t = 2*((2^t+1)/3) := rfl
example (m j : ℕ) : jonesSumPolynomial m j = C (m:ℤ) + ∑ i∈range j, X^(i+1) := rfl
example : PaperConjecture ↔ ∀ k : ℕ,0<k → ∀ j : ℕ,parameter k-k≤j →
    (Irreducible ((jonesSumPolynomial (jonesConstant (parameter k)) j).map (Int.castRingHom ℚ)) ↔
     j≠parameter k) := Iff.rfl
example : PaperConjecture ↔ ∀ j : ℕ,2≤j → ∀ A : ℤ[X],factorBank j A → ¬passes j A :=
  jones_conjecture_iff_unit_tests
example (j : ℕ) (hj : 0<j) : exceptions j =
    (fun A=>exponentOf A j) '' {A : ℤ[X] | factorBank j A ∧ passes j A} := exact_decoding hj
example (j : ℕ) (A : ℤ[X]) : exponentOf A j =
    Nat.log 2 (3*(-((jonesSumPolynomial 0 j %ₘ A).coeff 0)).toNat-2)-1 := rfl
example (j : ℕ) (A : ℤ[X]) : passes j A ↔ Odd (exponentOf A j) ∧ 3≤exponentOf A j ∧
    j≠exponentOf A j ∧ jonesSumPolynomial 0 j %ₘ A=C (-(jonesConstant (exponentOf A j):ℤ)) := Iff.rfl
example (j : ℕ) (s u : Finset (Node j)) (v : Node j→Tower j) :
    equation s u v ↔ (∀ i∈u, SupportedUnit (v i)) ∧ (∀ i∉u, v i=1) ∧
    (∑ i∈u,weight s point i*v i)=1 ∧
    (∀ w⊆u,w.Nonempty → ∑ i∈w,weight s point i*v i≠0) := Iff.rfl
example (K : Type) [Field K] [NumberField K] (x : K) (h : SupportedUnit x) :
    Units.mk0 x h.1 ∈ (finitePlaces K).unit K := ordinary_unit K h
example (K : Type) [Field K] [NumberField K] :
    EvertseInput K ↔ ∀ (ι : Type) [Fintype ι] [Nonempty ι] (a : ι→K), (∀ i,a i≠0) →
    ∃ S : Finset (ι→K), S.card≤(2^35*(Fintype.card ι)^2)^((Fintype.card ι)^3*placeCount K) ∧
      ∀ w,ordinaryEquation a w → w∈S := Iff.rfl
example (j : ℕ) (hj : 0<j) (input : EvertseInput (Tower j)) : (exceptions j).Finite ∧
    (exceptions j).ncard ≤ j*2^j*(2^35*j^2)^(j^3*(3*j.factorial)) :=
  fixed_degree_exception_bound hj input
#check jones_rational_root_iff
#check prescribed_degree_reducible
#check ordinaryEquation
#check tower_degree_le
#check fixed_degree_eventual
#print axioms CunninghamChain.IsFirstKindChainOfLength
#print axioms CunninghamChain.IsSecondKindChainOfLength
#print axioms CunninghamChain.JonesUnitEquations.EvertseInput
#print axioms CunninghamChain.JonesUnitEquations.Node
#print axioms CunninghamChain.JonesUnitEquations.Node._proof_1
#print axioms CunninghamChain.JonesUnitEquations.Node._proof_2
#print axioms CunninghamChain.JonesUnitEquations.Nonvanishing
#print axioms CunninghamChain.JonesUnitEquations.Nonvanishing.eq_1
#print axioms CunninghamChain.JonesUnitEquations.PaperConjecture
#print axioms CunninghamChain.JonesUnitEquations.SupportedUnit
#print axioms CunninghamChain.JonesUnitEquations.Tower
#print axioms CunninghamChain.JonesUnitEquations.above
#print axioms CunninghamChain.JonesUnitEquations.above.congr_simp
#print axioms CunninghamChain.JonesUnitEquations.conjugate_degree
#print axioms CunninghamChain.JonesUnitEquations.conjugate_degree._simp_1_1
#print axioms CunninghamChain.JonesUnitEquations.conjugate_degree._simp_1_2
#print axioms CunninghamChain.JonesUnitEquations.conjugate_degree._simp_1_3
#print axioms CunninghamChain.JonesUnitEquations.conjugate_degree._simp_1_4
#print axioms CunninghamChain.JonesUnitEquations.conjugate_degree._simp_1_5
#print axioms CunninghamChain.JonesUnitEquations.conjugate_degree._simp_1_6
#print axioms CunninghamChain.JonesUnitEquations.conjugate_degree._simp_1_7
#print axioms CunninghamChain.JonesUnitEquations.count_from_equations
#print axioms CunninghamChain.JonesUnitEquations.decode
#print axioms CunninghamChain.JonesUnitEquations.decode.eq_1
#print axioms CunninghamChain.JonesUnitEquations.decode_eq
#print axioms CunninghamChain.JonesUnitEquations.equation
#print axioms CunninghamChain.JonesUnitEquations.eval_mem
#print axioms CunninghamChain.JonesUnitEquations.evaluation_determines_factor
#print axioms CunninghamChain.JonesUnitEquations.evertseBound
#print axioms CunninghamChain.JonesUnitEquations.evertse_mono
#print axioms CunninghamChain.JonesUnitEquations.exact_decoding
#print axioms CunninghamChain.JonesUnitEquations.exact_decoding._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.exceptions
#print axioms CunninghamChain.JonesUnitEquations.exponentOf
#print axioms CunninghamChain.JonesUnitEquations.exponentOf.eq_1
#print axioms CunninghamChain.JonesUnitEquations.extend_equation_bank
#print axioms CunninghamChain.JonesUnitEquations.extract_subsum
#print axioms CunninghamChain.JonesUnitEquations.extract_subsum._simp_1_2
#print axioms CunninghamChain.JonesUnitEquations.extract_subsum._simp_1_3
#print axioms CunninghamChain.JonesUnitEquations.extract_tuple
#print axioms CunninghamChain.JonesUnitEquations.factorBank
#print axioms CunninghamChain.JonesUnitEquations.factor_unit
#print axioms CunninghamChain.JonesUnitEquations.fibre
#print axioms CunninghamChain.JonesUnitEquations.fibre._f
#print axioms CunninghamChain.JonesUnitEquations.fibre._sunfold
#print axioms CunninghamChain.JonesUnitEquations.fibre.match_1
#print axioms CunninghamChain.JonesUnitEquations.fibreQ
#print axioms CunninghamChain.JonesUnitEquations.fibre_coeff_low
#print axioms CunninghamChain.JonesUnitEquations.fibre_coeff_low._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.fibre_coeff_low._proof_1_2
#print axioms CunninghamChain.JonesUnitEquations.fibre_coeff_low._proof_1_3
#print axioms CunninghamChain.JonesUnitEquations.fibre_irreducible
#print axioms CunninghamChain.JonesUnitEquations.fibre_irreducible._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.fibre_irreducible._proof_1_2
#print axioms CunninghamChain.JonesUnitEquations.fibre_nonzero_root
#print axioms CunninghamChain.JonesUnitEquations.fibre_shape
#print axioms CunninghamChain.JonesUnitEquations.fibre_shape._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.fibre_succ
#print axioms CunninghamChain.JonesUnitEquations.fibre_zero
#print axioms CunninghamChain.JonesUnitEquations.finitePlaces
#print axioms CunninghamChain.JonesUnitEquations.finitePlaces._proof_1
#print axioms CunninghamChain.JonesUnitEquations.finite_places_bound
#print axioms CunninghamChain.JonesUnitEquations.fixedDegreeBound
#print axioms CunninghamChain.JonesUnitEquations.fixedSample
#print axioms CunninghamChain.JonesUnitEquations.fixedSample._proof_1
#print axioms CunninghamChain.JonesUnitEquations.fixedSample._proof_2
#print axioms CunninghamChain.JonesUnitEquations.fixedSample.eq_1
#print axioms CunninghamChain.JonesUnitEquations.fixed_degree_eventual
#print axioms CunninghamChain.JonesUnitEquations.fixed_degree_eventual._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.fixed_degree_exception_bound
#print axioms CunninghamChain.JonesUnitEquations.fixed_degree_exception_bound._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.integral_mem
#print axioms CunninghamChain.JonesUnitEquations.inv_six_mem
#print axioms CunninghamChain.JonesUnitEquations.inv_three_mem
#print axioms CunninghamChain.JonesUnitEquations.inv_two_mem
#print axioms CunninghamChain.JonesUnitEquations.jones_conjecture_iff_unit_tests
#print axioms CunninghamChain.JonesUnitEquations.jones_conjecture_iff_unit_tests._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.localRing
#print axioms CunninghamChain.JonesUnitEquations.localRing._proof_1
#print axioms CunninghamChain.JonesUnitEquations.localRing_le_integer
#print axioms CunninghamChain.JonesUnitEquations.node_count
#print axioms CunninghamChain.JonesUnitEquations.node_eq
#print axioms CunninghamChain.JonesUnitEquations.node_eq_int
#print axioms CunninghamChain.JonesUnitEquations.ordinaryEquation
#print axioms CunninghamChain.JonesUnitEquations.ordinary_unit
#print axioms CunninghamChain.JonesUnitEquations.paper_iff_no_exceptions
#print axioms CunninghamChain.JonesUnitEquations.paper_iff_no_exceptions._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.paper_iff_no_exceptions._proof_1_2
#print axioms CunninghamChain.JonesUnitEquations.paper_iff_no_exceptions._proof_1_3
#print axioms CunninghamChain.JonesUnitEquations.paper_iff_no_exceptions._proof_1_4
#print axioms CunninghamChain.JonesUnitEquations.paper_iff_no_exceptions._proof_1_5
#print axioms CunninghamChain.JonesUnitEquations.parameter
#print axioms CunninghamChain.JonesUnitEquations.passes
#print axioms CunninghamChain.JonesUnitEquations.placeCount
#print axioms CunninghamChain.JonesUnitEquations.placeCount.congr_simp
#print axioms CunninghamChain.JonesUnitEquations.placeCount.eq_1
#print axioms CunninghamChain.JonesUnitEquations.place_count_le
#print axioms CunninghamChain.JonesUnitEquations.point
#print axioms CunninghamChain.JonesUnitEquations.point._proof_1
#print axioms CunninghamChain.JonesUnitEquations.point.eq_1
#print axioms CunninghamChain.JonesUnitEquations.point_injective
#print axioms CunninghamChain.JonesUnitEquations.prescribed_degree_reducible
#print axioms CunninghamChain.JonesUnitEquations.prescribed_degree_reducible._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.prescribed_degree_reducible._proof_1_2
#print axioms CunninghamChain.JonesUnitEquations.prime_place_bounds
#print axioms CunninghamChain.JonesUnitEquations.product_at_fibre
#print axioms CunninghamChain.JonesUnitEquations.read_exponent
#print axioms CunninghamChain.JonesUnitEquations.read_exponent._proof_1_2
#print axioms CunninghamChain.JonesUnitEquations.read_exponent._proof_1_4
#print axioms CunninghamChain.JonesUnitEquations.reciprocal_mem
#print axioms CunninghamChain.JonesUnitEquations.reciprocal_mem._simp_1_1
#print axioms CunninghamChain.JonesUnitEquations.reciprocal_mem._simp_1_2
#print axioms CunninghamChain.JonesUnitEquations.reciprocal_mem._simp_1_3
#print axioms CunninghamChain.JonesUnitEquations.reciprocal_mem._simp_1_4
#print axioms CunninghamChain.JonesUnitEquations.reciprocal_mem._simp_1_5
#print axioms CunninghamChain.JonesUnitEquations.reciprocal_mem._simp_1_6
#print axioms CunninghamChain.JonesUnitEquations.reciprocal_mem._simp_1_7
#print axioms CunninghamChain.JonesUnitEquations.recover_constant
#print axioms CunninghamChain.JonesUnitEquations.recover_constant._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.recover_factor
#print axioms CunninghamChain.JonesUnitEquations.recover_factor._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.recover_parameter
#print axioms CunninghamChain.JonesUnitEquations.recover_parameter._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.recoveredConstant
#print axioms CunninghamChain.JonesUnitEquations.recoveredConstant.eq_1
#print axioms CunninghamChain.JonesUnitEquations.remainder_constant
#print axioms CunninghamChain.JonesUnitEquations.restrict_equation
#print axioms CunninghamChain.JonesUnitEquations.sample
#print axioms CunninghamChain.JonesUnitEquations.sample._proof_1
#print axioms CunninghamChain.JonesUnitEquations.sample_size
#print axioms CunninghamChain.JonesUnitEquations.short_split
#print axioms CunninghamChain.JonesUnitEquations.short_split._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.short_split._simp_1_2
#print axioms CunninghamChain.JonesUnitEquations.three_constant
#print axioms CunninghamChain.JonesUnitEquations.three_constant._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.towerNumberField
#print axioms CunninghamChain.JonesUnitEquations.tower_degree_le
#print axioms CunninghamChain.JonesUnitEquations.unique_decoding
#print axioms CunninghamChain.JonesUnitEquations.unit_interpolation
#print axioms CunninghamChain.JonesUnitEquations.value
#print axioms CunninghamChain.JonesUnitEquations.value.eq_1
#print axioms CunninghamChain.JonesUnitEquations.weight
#print axioms CunninghamChain.JonesUnitEquations.weight.eq_1
#print axioms CunninghamChain.JonesUnitEquations.weight_ne_zero
#print axioms CunninghamChain.JonesUnitEquations.weight_nonzero
#print axioms CunninghamChain.JonesUnitEquations.zero_identity
#print axioms CunninghamChain.firstKindTerm
#print axioms CunninghamChain.jonesConstant
#print axioms CunninghamChain.jonesSumPolynomial
#print axioms CunninghamChain.jones_rational_root_iff
#print axioms CunninghamChain.secondKindTerm
#print axioms Lagrange.leadingCoeff_eq_sum
#print axioms Polynomial.Gal.card_of_separable
#print axioms Set.unit
open Lean in
run_cmd do
  let env ← getEnv
  let targets : List String := []
  for target in targets do
    let some (n, _) := env.constants.toList.find? (fun (n, _) => n.toString == target)
      | throwError "missing private declaration {target}"
    let axioms ← collectAxioms n
    if axioms.isEmpty then
      logInfo m!"'{target}' does not depend on any axioms"
    else
      let names := String.intercalate ", " (axioms.toList.map Name.toString)
      logInfo m!"'{target}' depends on axioms: [{names}]"
