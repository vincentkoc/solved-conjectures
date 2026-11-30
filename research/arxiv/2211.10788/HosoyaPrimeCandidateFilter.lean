import FormalConjectures.Arxiv.«2211.10788».LucasFibonacciSumPrimes
import Mathlib.NumberTheory.PrimeCounting

/-! Candidates attaining a Lucas–Fibonacci residue at each testing prime. -/
namespace Arxiv.«2211.10788».HosoyaDetectorSieve
open Finset
open scoped Classical
noncomputable section

def passing (Y X A : ℕ) := (range X).filter fun n =>
  ∀ p ∈ Y.primesLE, ∃ j : ℕ, lucasFibonacciSum j ≡ A+n [MOD p]

end
end Arxiv.«2211.10788».HosoyaDetectorSieve

#print axioms Arxiv.«2211.10788».HosoyaDetectorSieve.passing
