import HosoyaPrimeHurwitzCriterion
import HosoyaPrimeBeattyCompanion
import Lean

/-! Compare the source prime-value and same-index questions with the all-prime approximation constants. -/
set_option pp.fullNames true
open Arxiv.«2211.10788» Arxiv.«2211.10788».PrimeApproximation Nat Real
open Filter
open scoped Classical ENNReal

open Lean in
run_cmd do
  let env ← getEnv
  let modules : List Name := [`HosoyaPrimeApproximationForm,`HosoyaPrimeApproximationOrbits,`HosoyaPrimeApproximationError,`HosoyaPrimeNearestNumerators,`HosoyaPrimeApproximationGap,`HosoyaPrimeDenominatorLiminf,`HosoyaPrimeHurwitzCriterion,`HosoyaPrimeBeattyCompanion]
  for modName in modules do
    let some idx := env.getModuleIdx? modName | throwError "missing module {modName}"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      unless env.contains n && env.getModuleIdxFor? n == some idx do
        throwError "declaration owner mismatch {modName} {n}"

#check (infinitely_many_lucas_fibonacci_sum_primes :
  {p : ℕ | p.Prime ∧ ∃ n,p=lucasFibonacciSum n}.Infinite)
example (n : ℕ) : lucasFibonacciSum n=2*fib n+fib (n+2) := rfl
example (m : ℕ) : lowerNeighborAtAddTwo m=2*fib (m+2)+fib m := rfl
example (p : ℕ) : IsLowerNeighborValue p ↔ p=3 ∨ ∃ m,p=lowerNeighborAtAddTwo m := Iff.rfl
example : Arxiv.«2211.10788».PrimeApproximation.slope false=(7-Real.sqrt 5)/22 := by simp [Arxiv.«2211.10788».PrimeApproximation.slope,orient,sub_eq_add_neg]
example : Arxiv.«2211.10788».PrimeApproximation.slope true=(7+Real.sqrt 5)/22 := by simp [Arxiv.«2211.10788».PrimeApproximation.slope,orient]
example (b : Bool) : primeLiminf b=liminf
    (fun p : ℕ=>ENNReal.ofReal ((p:ℝ)*|(round (Arxiv.«2211.10788».PrimeApproximation.slope b*p):ℝ)-Arxiv.«2211.10788».PrimeApproximation.slope b*p|))
    (atTop ⊓ 𝓟 {p : ℕ | p.Prime}) := rfl
example : {p : ℕ | p.Prime ∧ ∃ n,p=lucasFibonacciSum n}.Infinite ↔
    primeLiminf false=ENNReal.ofReal (1/Real.sqrt 5) := upstream_iff_prime_liminf
example : {p : ℕ | p.Prime ∧ IsLowerNeighborValue p}.Infinite ↔
    primeLiminf true=ENNReal.ofReal (1/Real.sqrt 5) := lower_paper_iff_prime_liminf
example (b : Bool) (fin : (hits b).Finite) :
    ENNReal.ofReal (Real.sqrt 5)≤primeLiminf b := gap_of_finite b fin
example {p : ℕ} (hp : p.Prime) (big : 22≤p) :
    (∃ n,p=lucasFibonacciSum n) ↔ score false p<2 := score_at_prime false hp big
example (p : ℕ) : companion p=(round (((27+7*Real.sqrt 5)/22)*p)).toNat := by
  unfold companion
  rw [show 7*Arxiv.«2211.10788».PrimeApproximation.slope true-1=(27+7*Real.sqrt 5)/22 by simp [Arxiv.«2211.10788».PrimeApproximation.slope,orient];ring]
example :
    (∃ m : ℕ,6 < m+2 ∧ (lowerNeighborAtAddTwo m).Prime ∧ (lucasFibonacciSum (m+2)).Prime) ↔
    ∃ p : ℕ,22≤p ∧ p.Prime ∧ score true p<2 ∧ (companion p).Prime :=
  third_pair_iff_prime_approximation
#print axioms Arxiv.«2211.10788».IsLowerNeighborValue
#print axioms Arxiv.«2211.10788».PrimeApproximation.absolute_lower
#print axioms Arxiv.«2211.10788».PrimeApproximation.accuracy
#print axioms Arxiv.«2211.10788».PrimeApproximation.along
#print axioms Arxiv.«2211.10788».PrimeApproximation.along_neBot
#print axioms Arxiv.«2211.10788».PrimeApproximation.closest
#print axioms Arxiv.«2211.10788».PrimeApproximation.closest_distance
#print axioms Arxiv.«2211.10788».PrimeApproximation.closest_positive
#print axioms Arxiv.«2211.10788».PrimeApproximation.companion
#print axioms Arxiv.«2211.10788».PrimeApproximation.companion._proof_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.constant_gap
#print axioms Arxiv.«2211.10788».PrimeApproximation.coordinate
#print axioms Arxiv.«2211.10788».PrimeApproximation.coordinate.eq_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.coordinate_error
#print axioms Arxiv.«2211.10788».PrimeApproximation.coordinate_square
#print axioms Arxiv.«2211.10788».PrimeApproximation.diagonal
#print axioms Arxiv.«2211.10788».PrimeApproximation.diagonal_iff_oriented
#print axioms Arxiv.«2211.10788».PrimeApproximation.diagonal_iff_oriented._proof_1_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.diagonal_iff_oriented._proof_1_2
#print axioms Arxiv.«2211.10788».PrimeApproximation.diagonal_iff_oriented._proof_1_3
#print axioms Arxiv.«2211.10788».PrimeApproximation.diagonal_iff_oriented._proof_1_4
#print axioms Arxiv.«2211.10788».PrimeApproximation.diagonal_iff_unit
#print axioms Arxiv.«2211.10788».PrimeApproximation.error_of_hit
#print axioms Arxiv.«2211.10788».PrimeApproximation.error_of_hit._proof_1_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.form
#print axioms Arxiv.«2211.10788».PrimeApproximation.form.eq_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.form_identity
#print axioms Arxiv.«2211.10788».PrimeApproximation.gap_of_finite
#print axioms Arxiv.«2211.10788».PrimeApproximation.gap_of_miss
#print axioms Arxiv.«2211.10788».PrimeApproximation.gap_of_miss._proof_1_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.gap_of_miss._proof_1_2
#print axioms Arxiv.«2211.10788».PrimeApproximation.hits
#print axioms Arxiv.«2211.10788».PrimeApproximation.infinite_iff_below_gap
#print axioms Arxiv.«2211.10788».PrimeApproximation.infinite_iff_hurwitz
#print axioms Arxiv.«2211.10788».PrimeApproximation.liminf_of_infinite
#print axioms Arxiv.«2211.10788».PrimeApproximation.lower_fib_witness
#print axioms Arxiv.«2211.10788».PrimeApproximation.lower_fib_witness._proof_1_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.lower_ge_threshold
#print axioms Arxiv.«2211.10788».PrimeApproximation.lower_ge_threshold._proof_1_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.lower_ge_threshold._proof_1_2
#print axioms Arxiv.«2211.10788».PrimeApproximation.lower_liminf
#print axioms Arxiv.«2211.10788».PrimeApproximation.lower_paper_iff_prime_liminf
#print axioms Arxiv.«2211.10788».PrimeApproximation.natural_norm
#print axioms Arxiv.«2211.10788».PrimeApproximation.natural_norm._proof_1_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.natural_norm._proof_1_2
#print axioms Arxiv.«2211.10788».PrimeApproximation.natural_norm._proof_1_3
#print axioms Arxiv.«2211.10788».PrimeApproximation.natural_norm._proof_1_4
#print axioms Arxiv.«2211.10788».PrimeApproximation.natural_norm._proof_1_5
#print axioms Arxiv.«2211.10788».PrimeApproximation.natural_norm._proof_1_6
#print axioms Arxiv.«2211.10788».PrimeApproximation.norm_gap
#print axioms Arxiv.«2211.10788».PrimeApproximation.norm_gap._proof_1_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.norm_gap._proof_1_3
#print axioms Arxiv.«2211.10788».PrimeApproximation.norm_gap._proof_1_4
#print axioms Arxiv.«2211.10788».PrimeApproximation.norm_gap._proof_1_5
#print axioms Arxiv.«2211.10788».PrimeApproximation.norm_gap._proof_1_6
#print axioms Arxiv.«2211.10788».PrimeApproximation.normalized
#print axioms Arxiv.«2211.10788».PrimeApproximation.normalized._proof_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.normalized.eq_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.orient
#print axioms Arxiv.«2211.10788».PrimeApproximation.orient.eq_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.primeLiminf
#print axioms Arxiv.«2211.10788».PrimeApproximation.recover_companion
#print axioms Arxiv.«2211.10788».PrimeApproximation.recover_companion._proof_1_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.recover_companion._proof_1_2
#print axioms Arxiv.«2211.10788».PrimeApproximation.remainderBound
#print axioms Arxiv.«2211.10788».PrimeApproximation.remainderBound._proof_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.remainderBound._proof_2
#print axioms Arxiv.«2211.10788».PrimeApproximation.remainder_nonneg
#print axioms Arxiv.«2211.10788».PrimeApproximation.remainder_tends_zero
#print axioms Arxiv.«2211.10788».PrimeApproximation.score
#print axioms Arxiv.«2211.10788».PrimeApproximation.score.eq_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.score_accuracy
#print axioms Arxiv.«2211.10788».PrimeApproximation.score_accuracy._simp_1_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.score_accuracy._simp_1_2
#print axioms Arxiv.«2211.10788».PrimeApproximation.score_accuracy._simp_1_3
#print axioms Arxiv.«2211.10788».PrimeApproximation.score_accuracy._simp_1_4
#print axioms Arxiv.«2211.10788».PrimeApproximation.score_accuracy._simp_1_5
#print axioms Arxiv.«2211.10788».PrimeApproximation.score_accuracy._simp_1_6
#print axioms Arxiv.«2211.10788».PrimeApproximation.score_accuracy._simp_1_7
#print axioms Arxiv.«2211.10788».PrimeApproximation.score_at_prime
#print axioms Arxiv.«2211.10788».PrimeApproximation.score_at_prime._proof_1_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.score_at_prime._proof_1_2
#print axioms Arxiv.«2211.10788».PrimeApproximation.score_at_prime._proof_1_3
#print axioms Arxiv.«2211.10788».PrimeApproximation.score_at_prime._proof_1_4
#print axioms Arxiv.«2211.10788».PrimeApproximation.score_nonneg
#print axioms Arxiv.«2211.10788».PrimeApproximation.score_of_diagonal
#print axioms Arxiv.«2211.10788».PrimeApproximation.signed_error
#print axioms Arxiv.«2211.10788».PrimeApproximation.slope
#print axioms Arxiv.«2211.10788».PrimeApproximation.slope._proof_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.slope._proof_2
#print axioms Arxiv.«2211.10788».PrimeApproximation.slope._proof_3
#print axioms Arxiv.«2211.10788».PrimeApproximation.slope.eq_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.small_error
#print axioms Arxiv.«2211.10788».PrimeApproximation.sqrt_five_bounds
#print axioms Arxiv.«2211.10788».PrimeApproximation.third_pair_iff_prime_approximation
#print axioms Arxiv.«2211.10788».PrimeApproximation.third_pair_iff_prime_approximation._proof_1_1
#print axioms Arxiv.«2211.10788».PrimeApproximation.third_pair_iff_prime_approximation._proof_1_2
#print axioms Arxiv.«2211.10788».PrimeApproximation.third_pair_iff_prime_approximation._proof_1_3
#print axioms Arxiv.«2211.10788».PrimeApproximation.unit_score
#print axioms Arxiv.«2211.10788».PrimeApproximation.universal_bound
#print axioms Arxiv.«2211.10788».PrimeApproximation.upstream_iff_prime_liminf
#print axioms Arxiv.«2211.10788».exists_lucasFibonacciSum_iff_pell
#print axioms Arxiv.«2211.10788».fib_pair_norm
#print axioms Arxiv.«2211.10788».lowerNeighborAtAddTwo
#print axioms Arxiv.«2211.10788».lower_diagonal_iff_pell
#print axioms Arxiv.«2211.10788».lucasFibonacciSum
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
