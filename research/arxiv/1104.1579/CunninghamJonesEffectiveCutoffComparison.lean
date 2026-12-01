import CunninghamJonesBoundedPaperCriterion
import Lean

/-! Compare the source range, ordinary S-unit and height normalizations, elementary cutoff and the two pinned chain predicates. -/
set_option pp.fullNames true
open CunninghamChain CunninghamChain.JonesUnitEquations Polynomial Finset NumberField
open Filter
open scoped Classical Polynomial

open Lean in
run_cmd do
  let env ← getEnv
  let modules : List Name := [`CunninghamJonesArchimedeanRoots,`CunninghamJonesCloseProductRatio,`CunninghamJonesEvaluationHeights,`CunninghamJonesFactorCoefficientHeights,`CunninghamJonesDistinctUnitRatios,`CunninghamJonesRootScale,`CunninghamJonesIntegralNodeHeights,`CunninghamJonesUnitHeightScale,`CunninghamJonesExponentialCutoff,`CunninghamJonesGyoryArchimedean,`CunninghamJonesGyoryNormalization,`CunninghamJonesParameterInequality,`CunninghamJonesEffectiveDegreeTest,`CunninghamJonesBoundedPaperCriterion]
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
example {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (N : ℕ) :
    GyoryInput σ N ↔ ∀ u : K,∀ hu : u≠0,Units.mk0 u hu∈(finitePlaces K).unit K → u≠1 →
    0<Height.logHeight₁ u →
      -(N:ℝ)*max 1 (Real.log (2*(Height.logHeight₁ u/Module.finrank ℚ K)))≤
        ((InfinitePlace.mk σ).mult:ℝ)*Real.log ‖σ u-1‖ := Iff.rfl
example (j : ℕ) : ratioScale j=
    2+4*(j.factorial*j+j*(j.factorial*(2*j+3)+j*(3*j.factorial))) := rfl
example (j N : ℕ) : parameterCutoff j N=
    (2*j)*(2+(2*N+1)*((4*2^j*(ratioScale j*(2*j))^(2*N))*(2*N+1)^(2*N)+1)) := rfl
example {j t N : ℕ} (σ : Tower j →+* ℂ) (hj : 0<j) (odd : Odd t)
    (s : ArchimedeanInput σ N) (large : parameterCutoff j N≤t) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ)) :=
  irreducible_at_cutoff s hj odd large
example (N : ℕ→ℕ) (h : ∀ j,2≤j → ∃ σ : Tower j →+* ℂ,GyoryInput σ (N j)) :
    PaperConjecture ↔ ∀ j : ℕ,2≤j → ∀ t∈range (parameterCutoff j (N j+j.factorial)),
      Odd t → 3≤t → j≠t → Irreducible
      ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ)) :=
  paper_iff_effective_degree_tests N h
#print axioms CunninghamChain.IsFirstKindChainOfLength
#print axioms CunninghamChain.IsSecondKindChainOfLength
#print axioms CunninghamChain.JonesUnitEquations.ArchimedeanInput
#print axioms CunninghamChain.JonesUnitEquations.ArchimedeanInput._proof_1
#print axioms CunninghamChain.JonesUnitEquations.GyoryInput
#print axioms CunninghamChain.JonesUnitEquations.GyoryInput._proof_1
#print axioms CunninghamChain.JonesUnitEquations.arch_input_mono
#print axioms CunninghamChain.JonesUnitEquations.arch_input_of_gyory
#print axioms CunninghamChain.JonesUnitEquations.arch_log_le_height
#print axioms CunninghamChain.JonesUnitEquations.at_complex
#print axioms CunninghamChain.JonesUnitEquations.close_factor
#print axioms CunninghamChain.JonesUnitEquations.cutoffConstant
#print axioms CunninghamChain.JonesUnitEquations.cutoffConstant.eq_1
#print axioms CunninghamChain.JonesUnitEquations.elementary_separation
#print axioms CunninghamChain.JonesUnitEquations.escape
#print axioms CunninghamChain.JonesUnitEquations.escape._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.evalScale
#print axioms CunninghamChain.JonesUnitEquations.exp_dominates
#print axioms CunninghamChain.JonesUnitEquations.exp_dominates._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.exp_dominates._proof_1_3
#print axioms CunninghamChain.JonesUnitEquations.exp_dominates._proof_1_4
#print axioms CunninghamChain.JonesUnitEquations.factor_coeff_bound
#print axioms CunninghamChain.JonesUnitEquations.factor_coeff_bound._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.factor_coeff_bound._proof_1_2
#print axioms CunninghamChain.JonesUnitEquations.factor_coeff_bound._proof_1_3
#print axioms CunninghamChain.JonesUnitEquations.factor_coeff_bound._proof_1_4
#print axioms CunninghamChain.JonesUnitEquations.factor_coeff_bound._proof_1_5
#print axioms CunninghamChain.JonesUnitEquations.factor_coeff_bound._proof_1_6
#print axioms CunninghamChain.JonesUnitEquations.factor_quotient_unit
#print axioms CunninghamChain.JonesUnitEquations.growthCutoff
#print axioms CunninghamChain.JonesUnitEquations.growthCutoff.eq_1
#print axioms CunninghamChain.JonesUnitEquations.height_eval_le
#print axioms CunninghamChain.JonesUnitEquations.height_int_le
#print axioms CunninghamChain.JonesUnitEquations.height_int_le._simp_1_1
#print axioms CunninghamChain.JonesUnitEquations.height_integral
#print axioms CunninghamChain.JonesUnitEquations.integral_node_disk
#print axioms CunninghamChain.JonesUnitEquations.irreducible_at_cutoff
#print axioms CunninghamChain.JonesUnitEquations.irreducible_at_cutoff._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.irreducible_at_cutoff._proof_1_3
#print axioms CunninghamChain.JonesUnitEquations.irreducible_at_cutoff._proof_1_4
#print axioms CunninghamChain.JonesUnitEquations.irreducible_at_cutoff._proof_1_6
#print axioms CunninghamChain.JonesUnitEquations.jones_complex_measure
#print axioms CunninghamChain.JonesUnitEquations.jones_complex_measure._simp_1_1
#print axioms CunninghamChain.JonesUnitEquations.jones_conjecture_iff_bounded_tests
#print axioms CunninghamChain.JonesUnitEquations.jones_conjecture_iff_bounded_tests._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.jones_conjecture_iff_bounded_tests._proof_1_2
#print axioms CunninghamChain.JonesUnitEquations.node_disk
#print axioms CunninghamChain.JonesUnitEquations.node_disk._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.node_eval_height
#print axioms CunninghamChain.JonesUnitEquations.node_eval_height._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.node_eval_height._proof_1_2
#print axioms CunninghamChain.JonesUnitEquations.node_height_uniform
#print axioms CunninghamChain.JonesUnitEquations.node_identity
#print axioms CunninghamChain.JonesUnitEquations.ordinary_unit
#print axioms CunninghamChain.JonesUnitEquations.paper_iff_effective_degree_tests
#print axioms CunninghamChain.JonesUnitEquations.paper_iff_effective_degree_tests._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.paper_iff_no_exceptions
#print axioms CunninghamChain.JonesUnitEquations.parameterCutoff
#print axioms CunninghamChain.JonesUnitEquations.parameterCutoff.eq_1
#print axioms CunninghamChain.JonesUnitEquations.parameter_inequality
#print axioms CunninghamChain.JonesUnitEquations.parameter_inequality._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.polynomial_ratio
#print axioms CunninghamChain.JonesUnitEquations.product_ratio
#print axioms CunninghamChain.JonesUnitEquations.ratioScale
#print axioms CunninghamChain.JonesUnitEquations.ratio_height
#print axioms CunninghamChain.JonesUnitEquations.root_ratio
#print axioms CunninghamChain.JonesUnitEquations.root_scale
#print axioms CunninghamChain.JonesUnitEquations.root_scale._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.tower_degree_le
#print axioms CunninghamChain.JonesUnitEquations.unequal_nodes
#print axioms CunninghamChain.JonesUnitEquations.unequal_nodes._proof_1_1
#print axioms CunninghamChain.JonesUnitEquations.unequal_nodes._proof_1_2
#print axioms CunninghamChain.JonesUnitEquations.unit_separation
#print axioms CunninghamChain.firstKindTerm
#print axioms CunninghamChain.jonesConstant
#print axioms CunninghamChain.jonesSumPolynomial
#print axioms CunninghamChain.jones_rational_root_iff
#print axioms CunninghamChain.secondKindTerm
#print axioms NumberField.logHeight₁_eq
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
