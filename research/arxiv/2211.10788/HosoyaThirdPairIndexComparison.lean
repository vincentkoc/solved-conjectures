import HosoyaThirdPairIndexClasses
import Lean

/-! Compare the paper’s same-index question and the separate pinned prime-value declaration. -/
set_option pp.fullNames true
open Arxiv.«2211.10788» Arxiv.«2211.10788».NeighboringPrimeIndex Nat
open scoped Classical

open Lean in
run_cmd do
  let env ← getEnv
  let modules : List Name := [`HosoyaThirdPairIndexClasses]
  for modName in modules do
    let some idx := env.getModuleIdx? modName | throwError "missing module {modName}"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      unless env.contains n && env.getModuleIdxFor? n == some idx do
        throwError "declaration owner mismatch {modName} {n}"

#check (infinitely_many_lucas_fibonacci_sum_primes :
  {p : ℕ | p.Prime ∧ ∃ n,p=lucasFibonacciSum n}.Infinite)
example (n : ℕ) : lucasFibonacciSum n=2*fib n+fib (n+2) := rfl
example (m : ℕ) : lowerNeighborAtAddTwo m=2*fib (m+2)+fib m := rfl

example (m : ℕ) (late : 6 < m+2) :
    (lucasFibonacciSum (m+2)).Prime ∧ (lowerNeighborAtAddTwo m).Prime ↔
      (m+2)%360∈([0,90,270]:List ℕ) ∧ IsAlmostPrime 2 (11*fib (m+2)^2-1) :=
  third_pair_iff late
example (m : ℕ) (away : ¬5∣m+2) :
    (lucasFibonacciSum (m+2)).Prime ∧ (lowerNeighborAtAddTwo m).Prime ↔
      m+2=2 ∨ m+2=6 := pairs_away_from_five m away
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.fib_returns
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.fib_returns._proof_1_1
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.fib_returns._proof_1_2
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.fib_returns._proof_1_3
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.instDecidablePermitted
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.pairs_away_from_five
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.pairs_away_from_five._proof_1_1
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.pairs_away_from_five._proof_1_2
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.pairs_away_from_five._proof_1_3
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.pairs_away_from_five._proof_1_4
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.pairs_away_from_five._proof_1_5
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.pairs_away_from_five._proof_1_6
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.pairs_away_from_five._proof_1_7
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.permitted
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.permitted.eq_1
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.prime_product_avoid
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.prime_product_avoid._proof_1_1
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.prime_product_avoid._simp_1_2
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.product_coprime
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.product_coprime._proof_1_1
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.product_coprime._proof_1_3
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.product_pair
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.residue_table
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.residue_table._proof_1_1
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.third_pair_iff
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.third_pair_iff._proof_1_1
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.third_pair_iff._proof_1_10
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.third_pair_iff._proof_1_4
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.third_pair_iff._proof_1_5
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.third_pair_iff._proof_1_6
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.third_pair_iff._simp_1_2
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.third_pair_iff._simp_1_3
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.third_pair_iff._simp_1_8
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.third_pair_iff._simp_1_9
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.third_pair_index
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.third_pair_index._proof_1_4
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.third_pair_index._simp_1_2
#print axioms Arxiv.«2211.10788».NeighboringPrimeIndex.third_pair_index._simp_1_3
#print axioms Arxiv.«2211.10788».lowerNeighborAtAddTwo
#print axioms Arxiv.«2211.10788».lucasFibonacciSum
#print axioms Arxiv.«2211.10788».neighboring_primes_iff_semiprime
