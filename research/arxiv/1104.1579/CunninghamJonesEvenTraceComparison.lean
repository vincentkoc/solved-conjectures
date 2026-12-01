import CunninghamJonesEvenTraceConjecture
import Lean

/-! Compare the effective even-degree reduction with the published question and canonical integer chains. -/
set_option pp.fullNames true
open CunninghamChain CunninghamChain.JonesEvenTrace Polynomial Finset
open scoped Classical Polynomial

open Lean in
run_cmd do
  let env ← getEnv
  let modules : List Name := [`CunninghamJonesEvenTraceHeight,`CunninghamJonesEvenTraceSymmetry,`CunninghamJonesEvenTraceDescent,`CunninghamJonesEvenTraceResolvent,`CunninghamJonesEvenTraceNonvanishing,`CunninghamJonesEvenTraceFamily,`CunninghamJonesEvenTraceCircle,`CunninghamJonesEvenTraceGalois,`CunninghamJonesEvenTraceGeneric,`CunninghamJonesEvenTraceApproximation,`CunninghamJonesEvenTraceFactor,`CunninghamJonesEvenTraceConjecture]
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


example {q m : ℕ} (hq : 0 < q) (hm : constantCutoff q < m) :
    Irreducible ((jonesSumPolynomial m (2*q)).map (Int.castRingHom ℚ)) :=
  irreducible_above_cutoff hq hm
example {q t : ℕ} (hq : 0 < q) (ot : Odd t) (late : parameterCutoff q < t) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) (2*q)).map (Int.castRingHom ℚ)) :=
  late_parameter hq ot late
example {q : ℕ} (hq : 0 < q) :
    (∀ k : ℕ, 0<k → let t:=2*((k+2)/2)+1
      t-k ≤ 2*q → (Irreducible ((jonesSumPolynomial (jonesConstant t) (2*q)).map
        (Int.castRingHom ℚ)) ↔ 2*q≠t)) ↔
    (∀ k : ℕ, 0<k → let t:=2*((k+2)/2)+1
      t ≤ parameterCutoff q → t-k ≤ 2*q →
        (Irreducible ((jonesSumPolynomial (jonesConstant t) (2*q)).map
        (Int.castRingHom ℚ)) ↔ 2*q≠t)) := paper_even_degree_iff_finite hq
#print axioms CunninghamChain.IsFirstKindChainOfLength
#print axioms CunninghamChain.IsSecondKindChainOfLength
#print axioms CunninghamChain.JonesDegreeTests.parameter_relation
#print axioms CunninghamChain.JonesEvenTrace.analyticBound
#print axioms CunninghamChain.JonesEvenTrace.atValue
#print axioms CunninghamChain.JonesEvenTrace.atValue.eq_1
#print axioms CunninghamChain.JonesEvenTrace.atValue_norm_bound
#print axioms CunninghamChain.JonesEvenTrace.cauchy_of_coeff_bound
#print axioms CunninghamChain.JonesEvenTrace.circle_coeff_bound
#print axioms CunninghamChain.JonesEvenTrace.circle_coeff_bound._simp_1_1
#print axioms CunninghamChain.JonesEvenTrace.circle_l2_bound
#print axioms CunninghamChain.JonesEvenTrace.circle_l2_bound._simp_1_1
#print axioms CunninghamChain.JonesEvenTrace.coefficientPoint
#print axioms CunninghamChain.JonesEvenTrace.coefficientPoint.eq_1
#print axioms CunninghamChain.JonesEvenTrace.constantCutoff
#print axioms CunninghamChain.JonesEvenTrace.coordinates
#print axioms CunninghamChain.JonesEvenTrace.coordinates.eq_1
#print axioms CunninghamChain.JonesEvenTrace.descend
#print axioms CunninghamChain.JonesEvenTrace.descend.eq_1
#print axioms CunninghamChain.JonesEvenTrace.descend_map
#print axioms CunninghamChain.JonesEvenTrace.descend_roots
#print axioms CunninghamChain.JonesEvenTrace.distinct_images
#print axioms CunninghamChain.JonesEvenTrace.distinct_images._proof_1_1
#print axioms CunninghamChain.JonesEvenTrace.distinct_images._proof_1_2
#print axioms CunninghamChain.JonesEvenTrace.elementary_value
#print axioms CunninghamChain.JonesEvenTrace.elementary_value._proof_1_2
#print axioms CunninghamChain.JonesEvenTrace.elementary_value._proof_1_3
#print axioms CunninghamChain.JonesEvenTrace.entry
#print axioms CunninghamChain.JonesEvenTrace.entry.eq_1
#print axioms CunninghamChain.JonesEvenTrace.equal_across
#print axioms CunninghamChain.JonesEvenTrace.express
#print axioms CunninghamChain.JonesEvenTrace.express._proof_1
#print axioms CunninghamChain.JonesEvenTrace.express.congr_simp
#print axioms CunninghamChain.JonesEvenTrace.express_eq
#print axioms CunninghamChain.JonesEvenTrace.generic_obstruction
#print axioms CunninghamChain.JonesEvenTrace.generic_shift
#print axioms CunninghamChain.JonesEvenTrace.integer_root_bound
#print axioms CunninghamChain.JonesEvenTrace.integral_trace
#print axioms CunninghamChain.JonesEvenTrace.irreducible_above_cutoff
#print axioms CunninghamChain.JonesEvenTrace.irreducible_above_cutoff._proof_1_1
#print axioms CunninghamChain.JonesEvenTrace.irreducible_above_cutoff._proof_1_2
#print axioms CunninghamChain.JonesEvenTrace.irreducible_above_cutoff._proof_1_3
#print axioms CunninghamChain.JonesEvenTrace.irreducible_above_cutoff._proof_1_4
#print axioms CunninghamChain.JonesEvenTrace.irreducible_above_cutoff._proof_1_5
#print axioms CunninghamChain.JonesEvenTrace.irreducible_above_cutoff._proof_1_6
#print axioms CunninghamChain.JonesEvenTrace.irreducible_above_cutoff._proof_1_7
#print axioms CunninghamChain.JonesEvenTrace.irreducible_above_cutoff._proof_1_8
#print axioms CunninghamChain.JonesEvenTrace.late_parameter
#print axioms CunninghamChain.JonesEvenTrace.late_parameter._proof_1_1
#print axioms CunninghamChain.JonesEvenTrace.late_real_part
#print axioms CunninghamChain.JonesEvenTrace.late_real_part._proof_1_1
#print axioms CunninghamChain.JonesEvenTrace.late_real_part._proof_1_2
#print axioms CunninghamChain.JonesEvenTrace.late_real_part._proof_1_3
#print axioms CunninghamChain.JonesEvenTrace.map_atValue
#print axioms CunninghamChain.JonesEvenTrace.map_coordinates
#print axioms CunninghamChain.JonesEvenTrace.nonzero_at_symmetric_roots
#print axioms CunninghamChain.JonesEvenTrace.numbered_isRoot
#print axioms CunninghamChain.JonesEvenTrace.numbered_roots
#print axioms CunninghamChain.JonesEvenTrace.obstruction
#print axioms CunninghamChain.JonesEvenTrace.obstruction.eq_1
#print axioms CunninghamChain.JonesEvenTrace.obstructionBound
#print axioms CunninghamChain.JonesEvenTrace.obstructionBound.eq_1
#print axioms CunninghamChain.JonesEvenTrace.obstruction_map
#print axioms CunninghamChain.JonesEvenTrace.obstruction_roots
#print axioms CunninghamChain.JonesEvenTrace.obstruction_zero
#print axioms CunninghamChain.JonesEvenTrace.paper_even_degree_iff_finite
#print axioms CunninghamChain.JonesEvenTrace.paper_even_degree_iff_finite._proof_1_1
#print axioms CunninghamChain.JonesEvenTrace.parameterCutoff
#print axioms CunninghamChain.JonesEvenTrace.parameterPolynomial
#print axioms CunninghamChain.JonesEvenTrace.parameter_eval
#print axioms CunninghamChain.JonesEvenTrace.parameter_nonzero
#print axioms CunninghamChain.JonesEvenTrace.parameter_nonzero._proof_1_1
#print axioms CunninghamChain.JonesEvenTrace.parameter_root_lt_bound
#print axioms CunninghamChain.JonesEvenTrace.partial_sum_zero
#print axioms CunninghamChain.JonesEvenTrace.product_symmetric
#print axioms CunninghamChain.JonesEvenTrace.product_symmetric._simp_1_2
#print axioms CunninghamChain.JonesEvenTrace.product_symmetric._simp_1_3
#print axioms CunninghamChain.JonesEvenTrace.proper_sum_ne_zero
#print axioms CunninghamChain.JonesEvenTrace.rename_entry
#print axioms CunninghamChain.JonesEvenTrace.rootPolynomial
#print axioms CunninghamChain.JonesEvenTrace.rootPolynomial.eq_1
#print axioms CunninghamChain.JonesEvenTrace.rootPolynomial_join
#print axioms CunninghamChain.JonesEvenTrace.root_equations
#print axioms CunninghamChain.JonesEvenTrace.root_equations._simp_1_1
#print axioms CunninghamChain.JonesEvenTrace.root_radius
#print axioms CunninghamChain.JonesEvenTrace.shifted
#print axioms CunninghamChain.JonesEvenTrace.shifted.eq_1
#print axioms CunninghamChain.JonesEvenTrace.shifted_coeff
#print axioms CunninghamChain.JonesEvenTrace.shifted_coeff._proof_1_2
#print axioms CunninghamChain.JonesEvenTrace.shifted_coeff._proof_1_3
#print axioms CunninghamChain.JonesEvenTrace.shifted_coeff._proof_1_4
#print axioms CunninghamChain.JonesEvenTrace.shifted_coeff._proof_1_5
#print axioms CunninghamChain.JonesEvenTrace.shifted_coeff._proof_1_6
#print axioms CunninghamChain.JonesEvenTrace.shifted_map
#print axioms CunninghamChain.JonesEvenTrace.shifted_shape
#print axioms CunninghamChain.JonesEvenTrace.shifted_shape._proof_1_1
#print axioms CunninghamChain.JonesEvenTrace.shifted_succ
#print axioms CunninghamChain.JonesEvenTrace.small_real_part
#print axioms CunninghamChain.JonesEvenTrace.small_real_part._proof_1_1
#print axioms CunninghamChain.JonesEvenTrace.subsetProduct
#print axioms CunninghamChain.JonesEvenTrace.subsetProduct.eq_1
#print axioms CunninghamChain.JonesEvenTrace.subsetSum
#print axioms CunninghamChain.JonesEvenTrace.subsetSum.eq_1
#print axioms CunninghamChain.JonesEvenTrace.totalForm
#print axioms CunninghamChain.JonesEvenTrace.totalForm.eq_1
#print axioms CunninghamChain.JonesEvenTrace.totalValue
#print axioms CunninghamChain.JonesEvenTrace.totalValue.eq_1
#print axioms CunninghamChain.JonesEvenTrace.total_roots
#print axioms CunninghamChain.JonesEvenTrace.total_symmetric
#print axioms CunninghamChain.JonesEvenTrace.unit_fibre_radius
#print axioms CunninghamChain.JonesEvenTrace.unit_obstruction_bound
#print axioms CunninghamChain.JonesEvenTrace.valueBound
#print axioms CunninghamChain.JonesEvenTrace.value_entry
#print axioms CunninghamChain.JonesEvenTrace.vanishing_integer_trace
#print axioms CunninghamChain.JonesMonodromy.jones_geometric_symmetric
#print axioms CunninghamChain.JonesRunge.residual_bound
#print axioms CunninghamChain.JonesRunge.truncation_top
#print axioms CunninghamChain.firstKindTerm
#print axioms CunninghamChain.jonesConstant
#print axioms CunninghamChain.jonesSumPolynomial
#print axioms CunninghamChain.secondKindTerm
