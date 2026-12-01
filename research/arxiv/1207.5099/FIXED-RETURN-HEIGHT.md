# An effective height bound for subprime Fibonacci cycles

Fix a positive return length $L$. Every nonfixed positive ordered state $(x,y)$ returning after $L$ original steps satisfies
$$
\max(x,y)\le (2^{L+1}+2)^{2^L}.
$$
Consequently a finite search enumerates every such state, including every rotation of a cycle whose least period divides $L$. The search tests the original recurrence at each candidate. The bound proves termination even though it grows too fast for large periods. The fixed diagonal pairs have unbounded coordinates. [Height and exact finite set](SubprimeCycleEnumeration.lean) · [Pinned recurrence](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1207.5099/SubprimeFibonacci.lean)

## Proof

For a returning word of divisors, the two-coordinate recurrence gives a rational matrix with eigenvalue one. Expanding its trace over closed paths gives a sum of reciprocal products equal to one, and these products together contain every divisor in the word. If there are $M$ summands on $L$ indices, a denominator bound gives $M\prod d_i\le M^{2^L}$. The path count satisfies $M\le 2^{L+1}+2$. [Trace expansion](SubprimeCycleTrace.lean) · [Reciprocal product bound](SubprimeReciprocalProductHeight.lean) · [Actual divisor word](SubprimeCycleActualWord.lean)

The coordinates of a nonfixed positive periodic pair are coprime. Clearing denominators in an integral row of the return matrix bounds the second coordinate by the product of the divisors. Applying the same bound to the preceding state bounds the first coordinate. [Integral rows](SubprimeCycleIntegralRows.lean) · [Coordinate bounds](SubprimeCyclePrimitiveHeight.lean)

Guy, Khovanova and Salazar developed the signature and transfer-matrix approach to cycles and reported Bremner’s exclusion of two-run cycles through length 30. The bound here covers every positive return length. The question whether every positive starting pair eventually enters a cycle remains open. The earlier two-run theorem restricts the number of even terms. The active upstream reduction studies prefix growth on injective orbits. [Original paper](https://arxiv.org/abs/1207.5099) · [Two-run cycles](https://github.com/vincentkoc/solved-conjectures/pull/1297) · [Prefix reduction](https://github.com/lefttosolve2/open-math-agents/pull/130301)

## Original-source comparison

Seventeen independent kernel replays covered the pinned source, three earlier notebook modules and thirteen proof modules. Nineteen object parts matched development byte for byte. The audit checked 24 embedded reports, 131 named declarations including ten private declarations, and the six reports below. Every audited declaration used at most `propext`, `Classical.choice` and `Quot.sound`.

```lean
import SubprimeCycleEnumeration

/-! Compare the bounded nonfixed cycles with the original pair step and its
eventual-periodicity predicate, allowing arbitrary positive return lengths. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099»

#check (@Arxiv.«1207.5099».conjecture : ∀ x y : ℕ, 0 < x → 0 < y → EventuallyPeriodic (x,y))

example (s : ℕ × ℕ) : step s = (s.2, subprimePart (s.1+s.2)) := rfl

example (s : ℕ × ℕ) : EventuallyPeriodic s ↔
    ∃ n L : ℕ, 0 < L ∧ (step^[L]) ((step^[n]) s) = (step^[n]) s := Iff.rfl

example (x y L : ℕ) (hx : 0<x) (hy : 0<y) (hL : 0<L)
    (ret : (step^[L]) (x,y) = (x,y)) (hn : step (x,y) ≠ (x,y)) :
    max x y ≤ (2^(L+1)+2)^(2^L) := CycleHeight.original_height hx hy hL ret hn

example (x y L : ℕ) (hL : 0<L) :
    (x,y) ∈ CycleHeight.returningStates L ↔
      0<x ∧ 0<y ∧ (y,subprimePart (x+y)) ≠ (x,y) ∧ (step^[L]) (x,y)=(x,y) :=
  CycleHeight.mem_returningStates hL

#print axioms Arxiv.«1207.5099».CycleHeight.product_height
#print axioms Arxiv.«1207.5099».CycleHeight.closedPaths_mass
#print axioms Arxiv.«1207.5099».CycleHeight.actual_period_divisors
#print axioms Arxiv.«1207.5099».CycleHeight.period_height
#print axioms Arxiv.«1207.5099».CycleHeight.original_height
#print axioms Arxiv.«1207.5099».CycleHeight.mem_returningStates

end Arxiv.«1207.5099»
```
