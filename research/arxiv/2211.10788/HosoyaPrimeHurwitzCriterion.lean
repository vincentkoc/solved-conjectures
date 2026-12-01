import HosoyaPrimeDenominatorLiminf

/-! The two prime-value infinitude questions are exactly the extremal prime-denominator cases. -/
namespace Arxiv.«2211.10788».PrimeApproximation
open Real
open scoped ENNReal

theorem constant_gap : ENNReal.ofReal (1/sqrt 5)<ENNReal.ofReal (sqrt 5) := by
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
  apply (div_lt_iff₀ (by positivity : 0<sqrt 5)).mpr
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]

theorem infinite_iff_hurwitz (b : Bool) : (hits b).Infinite ↔
    primeLiminf b=ENNReal.ofReal (1/sqrt 5) := by
  refine ⟨liminf_of_infinite b,fun h=>?_⟩
  by_contra fin
  have g:=gap_of_finite b (Set.not_infinite.mp fin)
  rw [h] at g
  exact constant_gap.not_ge g

theorem infinite_iff_below_gap (b : Bool) : (hits b).Infinite ↔
    primeLiminf b<ENNReal.ofReal (sqrt 5) := by
  refine ⟨fun inf=>(liminf_of_infinite b inf) ▸ constant_gap,fun h=>?_⟩
  by_contra fin
  exact h.not_ge (gap_of_finite b (Set.not_infinite.mp fin))

theorem upstream_iff_prime_liminf : {p : ℕ | p.Prime ∧ ∃ n,p=lucasFibonacciSum n}.Infinite ↔
    primeLiminf false=ENNReal.ofReal (1/sqrt 5) := infinite_iff_hurwitz false

theorem lower_paper_iff_prime_liminf : {p : ℕ | p.Prime ∧ IsLowerNeighborValue p}.Infinite ↔
    primeLiminf true=ENNReal.ofReal (1/sqrt 5) := infinite_iff_hurwitz true

#print axioms upstream_iff_prime_liminf
#print axioms lower_paper_iff_prime_liminf
end Arxiv.«2211.10788».PrimeApproximation
