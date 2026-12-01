import HosoyaPaperPrimeWordReduction
import HosoyaPrimeRowDeterminants
import Lean

/-! Compare all three published questions, one-based physical coordinates, the gap-square test and the digit languages. -/
set_option pp.fullNames true
open Arxiv.«2211.10788» Arxiv.«2211.10788».DeterminantRows Nat
open Filter
open scoped Classical

open Lean in
run_cmd do
  let env ← getEnv
  let modules : List Name := [`HosoyaPrimeRowLucasTrace,`HosoyaPrimeRowNormDescent,`HosoyaPrimeRowFibonacciGap,`HosoyaPrimeRowSquareDecoder,`HosoyaPrimeRowDisplacementSize,`HosoyaPrimeRowPhysicalSquares,`HosoyaPrimeRowSquareCriterion,`HosoyaPrimeRowDigitSteps,`HosoyaPrimeRowDigitGrammar,`HosoyaPrimeInputRowIndex,`HosoyaPrimeFreePaperRows,`HosoyaPaperTrianglePrimeValues,`HosoyaTrianglePrimeWords,`HosoyaNeighborPrimeDigitValues,`HosoyaNeighborPrimeLanguages,`HosoyaPrimeBitPatterns,`HosoyaPaperPrimeWordReduction]
  for modName in modules do
    let some idx := env.getModuleIdx? modName | throwError "missing module {modName}"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      unless env.contains n && env.getModuleIdxFor? n == some idx do
        throwError "declaration owner mismatch {modName} {n}"

#check (infinitely_many_lucas_fibonacci_sum_primes :
  {p : ℕ | p.Prime ∧ ∃ n,p=lucasFibonacciSum n}.Infinite)
example (n : ℕ) : lucasFibonacciSum n=2*fib n+fib (n+2) := rfl
example (n : ℕ) : cell (3-1) (n+3-3)=lucasFibonacciSum n := paper_third_column n
example {r k : ℕ} (lo : 1≤k) (hi : k≤r) :
    (cell (k-1) (r-k):ℤ)=(fib (k+1):ℤ)*fib (r-k+2)-(fib k:ℤ)*fib (r-k+1) :=
  physical_determinant lo hi
example : paperTrianglePrimes ↔ {p : ℕ | p.Prime ∧ ∃ r k : ℕ,
    1≤k ∧ k≤r ∧ cell (k-1) (r-k)=p}.Infinite := Iff.rfl
example : paperPrimeFree ↔ {r : ℕ | r%3≠1 ∧ ∀ k : ℕ,1≤k → k≤r →
    ¬(cell (k-1) (r-k)).Prime}.Infinite := Iff.rfl
example (r p : ℕ) (hr : 6≤r) : rowHas r p ↔ p=fib (r-1) ∨
    (fib r<p ∧ p<fib (r+1) ∧ IsSquare (5*((traceLucas (r+2)-5*(p:ℤ))^2-16*(-1:ℤ)^(r+1)))) :=
  row_iff_square hr
example (p : ℕ) (hp : 13≤p) : (∃ r,rowHas r p) ↔
    p=fib (greatestFib p) ∨ rowSquare (greatestFib p) p := all_rows_iff_test hp
example : {p : ℕ | p.Prime ∧ ∃ n,p=lucasFibonacciSum n}.Infinite ↔
    {p : ℕ | p.Prime ∧ ∃ b : ℕ,2≤b ∧ p.zeckendorf=[b+5,b]}.Infinite :=
  upstream_iff_prime_digit_pairs
example : {p : ℕ | p.Prime ∧ (p=3 ∨ ∃ n,p=lowerNeighborAtAddTwo n)}.Infinite ↔
    {p : ℕ | p.Prime ∧ ∃ b : ℕ,2≤b ∧ p.zeckendorf=[b+5,b+3,b]}.Infinite :=
  lower_paper_iff_prime_digit_triples
example : paperTrianglePrimes ↔
    {p : ℕ | p.Prime ∧ ∃ s,primeLanguage s ∧ bitValue s=p}.Infinite :=
  paper_triangle_primes_iff_regular
example : paperPrimeFree ↔ ∀ B : ℕ,∃ r>B,r%3≠1 ∧ ¬(fib (r-1)).Prime ∧
    ∀ s,InteriorBits s → s.length+1=r → ¬(bitValue s).Prime := paper_prime_free_iff_regular
example (s : List Bool) : InteriorBits s ↔
    ∃ n : ℕ,∃ t,TailBits t ∧ s=(List.replicate n [true,false,false,false]).flatten++t := regex_form
#check unique_row_of_large_value
#check half_advance
#check TailBits.near
#check TailBits.far
#check TailBits.five
#check TailBits.six
#check TailBits.seven
#print axioms Arxiv.«2211.10788».DeterminantRows.InteriorBits
#print axioms Arxiv.«2211.10788».DeterminantRows.InteriorBits.below
#print axioms Arxiv.«2211.10788».DeterminantRows.InteriorBits.below.casesOn
#print axioms Arxiv.«2211.10788».DeterminantRows.InteriorBits.below.rec
#print axioms Arxiv.«2211.10788».DeterminantRows.InteriorBits.below.step
#print axioms Arxiv.«2211.10788».DeterminantRows.InteriorBits.below.tail
#print axioms Arxiv.«2211.10788».DeterminantRows.InteriorBits.brecOn
#print axioms Arxiv.«2211.10788».DeterminantRows.InteriorBits.casesOn
#print axioms Arxiv.«2211.10788».DeterminantRows.InteriorBits.rec
#print axioms Arxiv.«2211.10788».DeterminantRows.InteriorBits.recOn
#print axioms Arxiv.«2211.10788».DeterminantRows.InteriorBits.step
#print axioms Arxiv.«2211.10788».DeterminantRows.InteriorBits.tail
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.below
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.below.casesOn
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.below.extendFour
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.below.five
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.below.gapFive
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.below.gapTwo
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.below.rec
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.below.seven
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.below.six
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.brecOn
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.casesOn
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.extendFour
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.five
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.gapFive
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.gapTwo
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.rec
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.recOn
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.seven
#print axioms Arxiv.«2211.10788».DeterminantRows.RowWord.six
#print axioms Arxiv.«2211.10788».DeterminantRows.TailBits
#print axioms Arxiv.«2211.10788».DeterminantRows.TailBits.casesOn
#print axioms Arxiv.«2211.10788».DeterminantRows.TailBits.far
#print axioms Arxiv.«2211.10788».DeterminantRows.TailBits.five
#print axioms Arxiv.«2211.10788».DeterminantRows.TailBits.near
#print axioms Arxiv.«2211.10788».DeterminantRows.TailBits.rec
#print axioms Arxiv.«2211.10788».DeterminantRows.TailBits.recOn
#print axioms Arxiv.«2211.10788».DeterminantRows.TailBits.seven
#print axioms Arxiv.«2211.10788».DeterminantRows.TailBits.six
#print axioms Arxiv.«2211.10788».DeterminantRows.adjacentNorm
#print axioms Arxiv.«2211.10788».DeterminantRows.adjacentNorm.eq_1
#print axioms Arxiv.«2211.10788».DeterminantRows.advance_digits
#print axioms Arxiv.«2211.10788».DeterminantRows.advance_digits._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.all_rows_iff_digits
#print axioms Arxiv.«2211.10788».DeterminantRows.all_rows_iff_digits._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.all_rows_iff_digits._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.all_rows_iff_digits._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.all_rows_iff_digits._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.all_rows_iff_test
#print axioms Arxiv.«2211.10788».DeterminantRows.all_rows_iff_test._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.all_rows_iff_test._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.all_rows_iff_test._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.all_rows_iff_test._proof_1_5
#print axioms Arxiv.«2211.10788».DeterminantRows.all_rows_iff_test._proof_1_6
#print axioms Arxiv.«2211.10788».DeterminantRows.bitValue
#print axioms Arxiv.«2211.10788».DeterminantRows.bitValue._f
#print axioms Arxiv.«2211.10788».DeterminantRows.bitValue._sunfold
#print axioms Arxiv.«2211.10788».DeterminantRows.bitValue._unsafe_rec
#print axioms Arxiv.«2211.10788».DeterminantRows.bitValue.eq_1
#print axioms Arxiv.«2211.10788».DeterminantRows.bitValue.eq_2
#print axioms Arxiv.«2211.10788».DeterminantRows.bitValue.eq_def
#print axioms Arxiv.«2211.10788».DeterminantRows.bitValue.match_1
#print axioms Arxiv.«2211.10788».DeterminantRows.bits_to_word
#print axioms Arxiv.«2211.10788».DeterminantRows.bits_to_word._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.block
#print axioms Arxiv.«2211.10788».DeterminantRows.block.eq_1
#print axioms Arxiv.«2211.10788».DeterminantRows.boundary_cell
#print axioms Arxiv.«2211.10788».DeterminantRows.cell_trace
#print axioms Arxiv.«2211.10788».DeterminantRows.cell_trace._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.centre_five
#print axioms Arxiv.«2211.10788».DeterminantRows.centre_seven
#print axioms Arxiv.«2211.10788».DeterminantRows.centre_six
#print axioms Arxiv.«2211.10788».DeterminantRows.contains_prime_language
#print axioms Arxiv.«2211.10788».DeterminantRows.contains_prime_language._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.contains_prime_language._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.contains_prime_language._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.contains_prime_language._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.decodedRow
#print axioms Arxiv.«2211.10788».DeterminantRows.decodedRow.eq_1
#print axioms Arxiv.«2211.10788».DeterminantRows.digit_value_injective
#print axioms Arxiv.«2211.10788».DeterminantRows.double_fib_gt
#print axioms Arxiv.«2211.10788».DeterminantRows.double_fib_gt._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.double_fib_gt._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.double_fib_gt._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.double_fib_gt._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.entryTest
#print axioms Arxiv.«2211.10788».DeterminantRows.fib_norm
#print axioms Arxiv.«2211.10788».DeterminantRows.fib_norm._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.fib_product_trace
#print axioms Arxiv.«2211.10788».DeterminantRows.fib_product_trace._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.fib_product_trace._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.fib_product_trace._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.first_column_word
#print axioms Arxiv.«2211.10788».DeterminantRows.first_column_word._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.first_column_word._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.first_column_word._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.four_trace
#print axioms Arxiv.«2211.10788».DeterminantRows.four_trace._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.four_trace._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.four_trace._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.four_trace._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.gap_displacement
#print axioms Arxiv.«2211.10788».DeterminantRows.gap_displacement._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.gap_displacement._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.gap_displacement._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.halfCell
#print axioms Arxiv.«2211.10788».DeterminantRows.halfCell.eq_1
#print axioms Arxiv.«2211.10788».DeterminantRows.halfRow
#print axioms Arxiv.«2211.10788».DeterminantRows.halfRow.eq_1
#print axioms Arxiv.«2211.10788».DeterminantRows.half_advance
#print axioms Arxiv.«2211.10788».DeterminantRows.half_advance._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.half_advance._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.half_advance._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.half_one
#print axioms Arxiv.«2211.10788».DeterminantRows.half_one._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.half_one._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.half_one._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.half_size
#print axioms Arxiv.«2211.10788».DeterminantRows.half_size._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.half_size._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.half_size._proof_1_5
#print axioms Arxiv.«2211.10788».DeterminantRows.half_size._proof_1_6
#print axioms Arxiv.«2211.10788».DeterminantRows.half_two
#print axioms Arxiv.«2211.10788».DeterminantRows.half_zero
#print axioms Arxiv.«2211.10788».DeterminantRows.infinite_congr_tail
#print axioms Arxiv.«2211.10788».DeterminantRows.infinite_congr_tail._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.infinite_congr_tail._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.interior_gap
#print axioms Arxiv.«2211.10788».DeterminantRows.interior_gap._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.interior_gap._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.interior_gap._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.interior_word
#print axioms Arxiv.«2211.10788».DeterminantRows.interior_word._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.interior_word._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.interior_word._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.interior_word._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.interior_word._proof_1_5
#print axioms Arxiv.«2211.10788».DeterminantRows.interior_word._proof_1_6
#print axioms Arxiv.«2211.10788».DeterminantRows.interior_word._proof_1_7
#print axioms Arxiv.«2211.10788».DeterminantRows.lowerWord
#print axioms Arxiv.«2211.10788».DeterminantRows.lower_digit_pattern
#print axioms Arxiv.«2211.10788».DeterminantRows.lower_digit_pattern._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.lower_digit_pattern._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.lower_digit_pattern._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.lower_digit_pattern._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.lower_digit_pattern._proof_1_5
#print axioms Arxiv.«2211.10788».DeterminantRows.lower_digit_pattern._proof_1_6
#print axioms Arxiv.«2211.10788».DeterminantRows.lower_digit_value
#print axioms Arxiv.«2211.10788».DeterminantRows.lower_digit_value._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.lower_paper_iff_prime_digit_triples
#print axioms Arxiv.«2211.10788».DeterminantRows.lower_paper_iff_prime_digit_triples._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.lower_values_iff_digits
#print axioms Arxiv.«2211.10788».DeterminantRows.lower_values_iff_digits._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.lower_values_iff_digits._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.lucas_four
#print axioms Arxiv.«2211.10788».DeterminantRows.lucas_four._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.lucas_four._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.lucas_from_norm
#print axioms Arxiv.«2211.10788».DeterminantRows.lucas_from_norm._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.lucas_from_norm._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.lucas_from_norm._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.lucas_from_norm._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.lucas_from_norm._proof_1_5
#print axioms Arxiv.«2211.10788».DeterminantRows.lucas_norm
#print axioms Arxiv.«2211.10788».DeterminantRows.norm_pair_is_fibonacci
#print axioms Arxiv.«2211.10788».DeterminantRows.norm_pair_is_fibonacci._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.norm_pair_is_fibonacci._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.norm_pair_is_fibonacci._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.norm_pair_is_fibonacci._proof_1_5
#print axioms Arxiv.«2211.10788».DeterminantRows.norm_pair_is_fibonacci._proof_1_6
#print axioms Arxiv.«2211.10788».DeterminantRows.norm_pair_is_fibonacci._proof_1_7
#print axioms Arxiv.«2211.10788».DeterminantRows.norm_predecessor
#print axioms Arxiv.«2211.10788».DeterminantRows.paperPrimeFree
#print axioms Arxiv.«2211.10788».DeterminantRows.paperPrimeFree.eq_1
#print axioms Arxiv.«2211.10788».DeterminantRows.paperTrianglePrimes
#print axioms Arxiv.«2211.10788».DeterminantRows.paperTrianglePrimes.eq_1
#print axioms Arxiv.«2211.10788».DeterminantRows.paper_prime_free_iff_gap
#print axioms Arxiv.«2211.10788».DeterminantRows.paper_prime_free_iff_gap._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.paper_prime_free_iff_gap._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.paper_prime_free_iff_gap._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.paper_prime_free_iff_gap._proof_1_5
#print axioms Arxiv.«2211.10788».DeterminantRows.paper_prime_free_iff_regular
#print axioms Arxiv.«2211.10788».DeterminantRows.paper_prime_free_iff_regular._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.paper_prime_free_iff_regular._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.paper_prime_free_iff_regular._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.paper_prime_free_iff_regular._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.paper_third_column
#print axioms Arxiv.«2211.10788».DeterminantRows.paper_triangle_primes_iff
#print axioms Arxiv.«2211.10788».DeterminantRows.paper_triangle_primes_iff._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.paper_triangle_primes_iff._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.paper_triangle_primes_iff_regular
#print axioms Arxiv.«2211.10788».DeterminantRows.paper_triangle_primes_iff_words
#print axioms Arxiv.«2211.10788».DeterminantRows.paper_triangle_primes_iff_words._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.paper_triangle_primes_iff_words._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.physical_determinant
#print axioms Arxiv.«2211.10788».DeterminantRows.prefix_digit
#print axioms Arxiv.«2211.10788».DeterminantRows.prefix_digit._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.prefix_digit._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.prefix_digit._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.prefix_digit._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.prefix_digit._proof_1_5
#print axioms Arxiv.«2211.10788».DeterminantRows.prefix_digit._proof_1_6
#print axioms Arxiv.«2211.10788».DeterminantRows.prefix_digit._proof_1_7
#print axioms Arxiv.«2211.10788».DeterminantRows.primeFreeRow
#print axioms Arxiv.«2211.10788».DeterminantRows.primeLanguage
#print axioms Arxiv.«2211.10788».DeterminantRows.prime_free_iff_gap
#print axioms Arxiv.«2211.10788».DeterminantRows.prime_free_iff_words
#print axioms Arxiv.«2211.10788».DeterminantRows.product_bracket
#print axioms Arxiv.«2211.10788».DeterminantRows.product_bracket._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.product_bracket._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.product_bracket._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.product_bracket._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.regex_form
#print axioms Arxiv.«2211.10788».DeterminantRows.rowHas
#print axioms Arxiv.«2211.10788».DeterminantRows.rowSquare
#print axioms Arxiv.«2211.10788».DeterminantRows.row_half
#print axioms Arxiv.«2211.10788».DeterminantRows.row_half._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.row_half._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.row_half._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.row_half._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.row_half._proof_1_5
#print axioms Arxiv.«2211.10788».DeterminantRows.row_half._proof_1_6
#print axioms Arxiv.«2211.10788».DeterminantRows.row_half._proof_1_7
#print axioms Arxiv.«2211.10788».DeterminantRows.row_iff_digits
#print axioms Arxiv.«2211.10788».DeterminantRows.row_iff_digits._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.row_iff_digits._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.row_iff_square
#print axioms Arxiv.«2211.10788».DeterminantRows.row_iff_square._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.row_iff_square._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.row_iff_square._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.row_iff_square._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.row_iff_square._proof_1_5
#print axioms Arxiv.«2211.10788».DeterminantRows.row_large
#print axioms Arxiv.«2211.10788».DeterminantRows.row_of_square
#print axioms Arxiv.«2211.10788».DeterminantRows.row_of_square._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.row_of_square._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.row_of_square._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.row_of_square._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.row_of_square._proof_1_5
#print axioms Arxiv.«2211.10788».DeterminantRows.row_of_square._proof_1_6
#print axioms Arxiv.«2211.10788».DeterminantRows.row_square_of_cell
#print axioms Arxiv.«2211.10788».DeterminantRows.rowword_iff_bits
#print axioms Arxiv.«2211.10788».DeterminantRows.same_parity_of_sign
#print axioms Arxiv.«2211.10788».DeterminantRows.same_parity_of_sign._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.same_signed_displacement
#print axioms Arxiv.«2211.10788».DeterminantRows.second_column_word
#print axioms Arxiv.«2211.10788».DeterminantRows.second_column_word._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.second_column_word._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.second_column_word._proof_1_5
#print axioms Arxiv.«2211.10788».DeterminantRows.second_column_word.match_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.signs
#print axioms Arxiv.«2211.10788».DeterminantRows.signs_index
#print axioms Arxiv.«2211.10788».DeterminantRows.signs_index._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.single_digit
#print axioms Arxiv.«2211.10788».DeterminantRows.single_digit._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.square_displacement
#print axioms Arxiv.«2211.10788».DeterminantRows.square_displacement._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.square_displacement._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.square_displacement._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.square_displacement._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.traceLucas
#print axioms Arxiv.«2211.10788».DeterminantRows.trace_adjacent
#print axioms Arxiv.«2211.10788».DeterminantRows.trace_adjacent._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.trace_monotone_tail
#print axioms Arxiv.«2211.10788».DeterminantRows.trace_positive
#print axioms Arxiv.«2211.10788».DeterminantRows.trace_positive._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.trace_positive._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.trace_positive._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.trace_prime_to_five
#print axioms Arxiv.«2211.10788».DeterminantRows.trace_succ
#print axioms Arxiv.«2211.10788».DeterminantRows.trace_succ._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.trace_three
#print axioms Arxiv.«2211.10788».DeterminantRows.trace_three._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.trace_three._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.triangleWord
#print axioms Arxiv.«2211.10788».DeterminantRows.two_digits
#print axioms Arxiv.«2211.10788».DeterminantRows.two_digits._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.two_digits._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.two_digits._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.unique_row_of_large_value
#print axioms Arxiv.«2211.10788».DeterminantRows.unique_row_of_large_value._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.unique_row_of_large_value._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.unique_row_of_large_value._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.upperWord
#print axioms Arxiv.«2211.10788».DeterminantRows.upper_digit_pattern
#print axioms Arxiv.«2211.10788».DeterminantRows.upper_digit_pattern._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.upper_digit_value
#print axioms Arxiv.«2211.10788».DeterminantRows.upper_digit_value._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.upper_values_iff_digits
#print axioms Arxiv.«2211.10788».DeterminantRows.upper_values_iff_digits._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.upper_values_iff_digits._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.upstream_iff_prime_digit_pairs
#print axioms Arxiv.«2211.10788».DeterminantRows.value_block
#print axioms Arxiv.«2211.10788».DeterminantRows.value_replicate_false
#print axioms Arxiv.«2211.10788».DeterminantRows.value_zeros
#print axioms Arxiv.«2211.10788».DeterminantRows.word_has_cell
#print axioms Arxiv.«2211.10788».DeterminantRows.word_has_cell._proof_1_1
#print axioms Arxiv.«2211.10788».DeterminantRows.word_has_cell._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.word_has_cell._proof_1_3
#print axioms Arxiv.«2211.10788».DeterminantRows.word_has_cell._proof_1_4
#print axioms Arxiv.«2211.10788».DeterminantRows.word_has_cell._proof_1_5
#print axioms Arxiv.«2211.10788».DeterminantRows.word_has_cell._proof_1_6
#print axioms Arxiv.«2211.10788».DeterminantRows.word_has_cell._proof_1_7
#print axioms Arxiv.«2211.10788».DeterminantRows.word_has_cell._proof_1_8
#print axioms Arxiv.«2211.10788».DeterminantRows.word_has_cell._proof_1_9
#print axioms Arxiv.«2211.10788».DeterminantRows.word_to_bits
#print axioms Arxiv.«2211.10788».DeterminantRows.word_to_bits._proof_1_10
#print axioms Arxiv.«2211.10788».DeterminantRows.word_to_bits._proof_1_2
#print axioms Arxiv.«2211.10788».DeterminantRows.word_to_bits._proof_1_6
#print axioms Arxiv.«2211.10788».DeterminantRows.word_to_bits._proof_1_7
#print axioms Arxiv.«2211.10788».DeterminantRows.word_to_bits._proof_1_8
#print axioms Arxiv.«2211.10788».DeterminantRows.zeros
#print axioms Arxiv.«2211.10788».DeterminantRows.zeros.eq_1
#print axioms Arxiv.«2211.10788».lowerNeighborAtAddTwo
#print axioms Arxiv.«2211.10788».lucasFibonacciSum
#print axioms Nat.greatestFib
#print axioms Nat.zeckendorf
-- private-axiom-report _private.HosoyaPrimeBitPatterns.0.Arxiv.«2211.10788».DeterminantRows.bitValue.match_1.eq_1
-- private-axiom-report _private.HosoyaPrimeBitPatterns.0.Arxiv.«2211.10788».DeterminantRows.bitValue.match_1.eq_2
-- private-axiom-report _private.HosoyaPrimeBitPatterns.0.Arxiv.«2211.10788».DeterminantRows.bitValue.match_1.splitter
open Lean in
run_cmd do
  let env ← getEnv
  let targets : List String := ["_private.HosoyaPrimeBitPatterns.0.Arxiv.\u00ab2211.10788\u00bb.DeterminantRows.bitValue.match_1.eq_1", "_private.HosoyaPrimeBitPatterns.0.Arxiv.\u00ab2211.10788\u00bb.DeterminantRows.bitValue.match_1.eq_2", "_private.HosoyaPrimeBitPatterns.0.Arxiv.\u00ab2211.10788\u00bb.DeterminantRows.bitValue.match_1.splitter"]
  for target in targets do
    let some (n, _) := env.constants.toList.find? (fun (n, _) => n.toString == target)
      | throwError "missing private declaration {target}"
    let axioms ← collectAxioms n
    if axioms.isEmpty then
      logInfo m!"'{target}' does not depend on any axioms"
    else
      let names := String.intercalate ", " (axioms.toList.map Name.toString)
      logInfo m!"'{target}' depends on axioms: [{names}]"
