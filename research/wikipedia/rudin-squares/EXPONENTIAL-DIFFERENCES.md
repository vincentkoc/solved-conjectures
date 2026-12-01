# Squares in progressions with exponentially growing common differences

Let \(Q(N;q,a)\) count the squares among \(a,a+q,\ldots,a+(N-1)q\). For each fixed real \(c<2^{-35}\), there is an \(N_0(c)\) such that for every \(N\ge N_0(c)\), every \(q,a\ge1\) with \(\gcd(q,a)=1\), \((q,a)\ne(1,1)\), and
\[
\log q\le c\sqrt N\log N,
\qquad
Q(N;q,a)\le Q(N;24,1).
\]
The comparison is strict if \(q\ne24\). The integral version uses the cutoff \(D_N=N^{\lfloor\sqrt{N}/2^{35}\rfloor}\). If \(24n+1\) fails to attain the unrestricted maximum at a sufficiently large \(N\), every maximizing progression has \(q>D_N\). These conclusions hold uniformly in the initial term. [Original definitions and conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/RudinsConjecture.lean) · [Extremal comparison](RudinExponentialExtremal.lean)

## Roots in a residue class

Choose a factorization \(q=dm\) with \(\gcd(d,m)=1\). Square roots of progression entries lie in the classes \(r^2\equiv a\bmod d\). Within one class write \(x=r+dy\). Since \(d\) is a unit modulo \(m\), the resulting congruence in \(y\) is given by a monic quadratic. For \(2h+1\) distinct solutions, the Vandermonde determinant is divisible by \(m^{h^2}\). One obtains this divisibility by using the monic polynomials \(P^j,YP^j\) of successive degrees as a basis and factoring \(m^j\) from each corresponding row. Bounding the determinant by the width of the normalized roots, and then using the interval occupied by their squares, gives \(d^{2h+1}\le mN^{2h+1}\). This argument adapts the determinant proof of Cilleruelo and Granville’s Theorem 10. They credit Konyagin and Steger for the general polynomial congruence bound. [Cilleruelo–Granville, §4](https://arxiv.org/pdf/math/0608109#page=7) · [Quadratic congruence](RudinQuadraticVandermonde.lean) · [Fiber estimate](RudinUnitaryFibers.lean)

Consequently, if \(d\ge N^2\) and \(m<N^{2h+1}\), each root class contributes at most \(2h\) squares. The proof counts the distinct natural square roots of the original \(qn+a\) and applies this estimate separately on each class. [Counting the original squares](RudinUnitaryCount.lean)

## Choosing the factor

Let \(t=\lfloor N^{1/8}\rfloor\). For \(q\ge N^2\), choose whole prime-power factors of \(q\) to reach the threshold \(N^2\). Either at most sixteen suffice, giving at most \(4^{16}\) root classes, or one can take \(N^2\le d\le N^4\) with \(q\le N^2t^{t+1}\). In the first case take \(h=1+\lfloor\sqrt{N}/2^{35}\rfloor\). In the second take \(h=t+3\) and apply the earlier polynomial-range root estimate to \(d\). In both cases the count is eventually strictly smaller than \(Q(N;24,1)\). The earlier theorem handles \(q\le N^2\) and the common difference \(24\) itself. [Prime-power selection](RudinPrimarySelection.lean) · [Two ranges](RudinRootCountRanges.lean) · [Polynomial-range theorem](https://github.com/vincentkoc/solved-conjectures/pull/998)

The unrestricted strong conjecture asks for \(Q(N;24,1)=Q_{\max}(N)\) for every \(N\ge6\). The present result restricts \(q\) and applies eventually. The pinned uniqueness statement at small \(N\) has a documented counterexample at \(N=6\). The open reduction for the strong conjecture separates attainment of the supremum from the extremal comparison. [Uniqueness counterexample](https://github.com/google-deepmind/formal-conjectures/issues/4568) · [Strong-conjecture reduction](https://github.com/lefttosolve2/open-math-agents/pull/157325) Kravatskiy’s result under the \(abc\) conjecture gives a uniform order-of-growth estimate for arbitrary common differences. The exponential-window comparison here is unconditional. [Kravatskiy’s preprint](https://arxiv.org/abs/2611.37753)

## Kernel replay

The independent replay covered the pinned host, four modules from the polynomial-range result, and eight new modules. The 42 embedded reports, all 65 named notebook declarations (including ten private names), and six named reports from the original comparison used only standard axioms. Eleven object parts matched the development build directly. Four signed prerequisite modules store the input filename in their module-docstring warnings. Rebuilding those four with the same relative input spelling reproduced all four reference objects byte for byte, and each rebuilt module passed the independent kernel check.

```lean
import RudinExponentialExtremal

/-! Direct comparison with the pinned square count and the unrestricted supremum. -/

set_option pp.fullNames true

open Filter RudinsConjecture

example (N q a : ℕ) : Q N q a =
    {i : ℕ | i < N ∧ IsSquare (q*i+a)}.ncard := rfl

example (q a : ℕ) : IsNontrivial q a ↔ 1 ≤ q ∧ 1 ≤ a ∧ q.Coprime a ∧ (q,a) ≠ (1,1) := Iff.rfl

example (N : ℕ) : Qmax N = sSup {m : ℕ | ∃ q a : ℕ, IsNontrivial q a ∧ Q N q a = m} := rfl

#check (@RudinsConjecture.rudins_conjecture_strong :
  ∀ N : ℕ, 6 ≤ N → Q N 24 1 = Qmax N)

example : ∀ᶠ N : ℕ in atTop, ∀ q a : ℕ, IsNontrivial q a → q ≤ N^(N.sqrt / 34359738368) →
    Q N q a ≤ Q N 24 1 ∧ (Q N 24 1 ≤ Q N q a → q=24) :=
  Agreement.exponential_maximum

example (c : ℝ) (hc : c < 1/34359738368) : ∀ᶠ N : ℕ in atTop, ∀ q a : ℕ, IsNontrivial q a →
    Real.log (q:ℝ) ≤ c * Real.sqrt (N:ℝ) * Real.log N →
    Q N q a ≤ Q N 24 1 ∧ (Q N 24 1 ≤ Q N q a → q=24) :=
  Agreement.logarithmic_maximum c hc

example : ∀ᶠ N : ℕ in atTop, Q N 24 1 ≠ Qmax N →
    (∃ q a : ℕ, IsNontrivial q a ∧ Q N q a = Qmax N) ∧
    ∀ q a : ℕ, IsNontrivial q a → Q N q a = Qmax N → N^(N.sqrt / 34359738368) < q :=
  Agreement.maximizing_exponential_difference

#print axioms RudinsConjecture.Agreement.odd_spacing
#print axioms RudinsConjecture.Agreement.unitary_count
#print axioms RudinsConjecture.Agreement.select_primary_divisor
#print axioms RudinsConjecture.Agreement.exponential_maximum
#print axioms RudinsConjecture.Agreement.logarithmic_maximum
#print axioms RudinsConjecture.Agreement.maximizing_exponential_difference
```
