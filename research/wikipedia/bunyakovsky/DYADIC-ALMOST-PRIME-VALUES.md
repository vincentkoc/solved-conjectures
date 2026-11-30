# Simultaneous rough almost-prime values in dyadic intervals

Let \(\mathcal F\) be a finite set of integer polynomials. Assume that for each prime \(p\) there is a natural number \(m\) for which \(p\) divides none of the values \(f(m)\), \(f\in\mathcal F\). Write \(d=\sum_{f\in\mathcal F}\deg f\) and \(L=582d+65\). There is a constant \(c_{\mathcal F}>0\) such that for every fixed \(B\) and every sufficiently large integer \(X\), at least
\[
 c_{\mathcal F}\frac{X}{(1+\log(X+1))^d}
\]
integers \(X<n\le2X\) have both properties below.

- The product \(\prod_{f\in\mathcal F}|f(n)|\) is nonzero and has at most \(Ld+1\) prime factors counted with multiplicity.
- Every prime \(p\) dividing any of these values satisfies \(p>B\) and \(p^L>2X\).

The implicit threshold for \(X\) may depend on \(B\). The constant \(c_{\mathcal F}\) is independent of \(B\). The one-polynomial infinitude theorem also gives a smaller factor bound \((324d+32)d+1\) and \(p^{324d+33}>n\) for infinitely many inputs. [Simultaneous count](BunyakovskySimultaneousValues.lean) · [One-polynomial dyadic count](BunyakovskyDyadicCount.lean) · [Infinitude bound](BunyakovskyAlmostPrimeValues.lean)

## Relation to Bunyakovsky's conjecture

The pinned declaration assumes that a polynomial \(f\) is nonconstant and irreducible with positive leading coefficient, and satisfies the local condition above. It asks for infinitely many \(n\) with \(|f(n)|\) prime. The count here uses only the local condition and allows a bounded number of factors. Prime-value infinitude for every such \(f\) remains open. The direct comparison theorem uses the literal upstream type. Earlier reductions cover the linear and nonlinear cases and the translation to a prime-value existence question. [Pinned source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/Bunyakovsky.lean) · [Type comparison](BunyakovskyPolynomialResidues.lean) · [Degree split](https://github.com/lefttosolve2/open-math-agents/pull/8760) · [Translation reduction](https://github.com/lefttosolve2/open-math-agents/pull/136360)

Almost-prime polynomial values are a classical sieve application. Richert and Irving obtained much sharper factor bounds under their hypotheses even with prime arguments. Booker and Browning proved square-free almost-prime bounds for reducible polynomials whose irreducible factors have degree at most three, under their local hypotheses. The bounds here come from an elementary finite Brun sieve formalized in Lean. [Irving](https://doi.org/10.1112/blms/bdv035) · [Booker and Browning](https://arxiv.org/abs/1511.00601)

## Proof

For the one-polynomial result choose \(H=4d^2+2d+2\). The Chinese remainder theorem gives a progression \(b+Wt\) on which every value avoids prime divisors through \(H\). The step \(W\) is coprime to all larger primes. For a larger prime the number of forbidden classes for \(t\) is at most \(d\), by the root bound for the reduced polynomial. The reduction is nonzero by the local hypothesis. The number of forbidden classes is uniform under translation of the progression. [Small primes](BunyakovskySmallPrimeProgression.lean) · [Larger primes](BunyakovskyPolynomialResidues.lean)

Sieve the translated parameter interval using disjoint bands with successive cutoffs \(H^{2^j}\). The finite Brun remainder is bounded by \((J+1)Z^{288d+28}\), where \(Z=H^{2^J}\). Comparing each survival factor with \((1-1/p)^d\) costs a product of quadratic errors bounded below by \(1/2\). The Mertens bound then supplies the \(d\) logarithms. At \(Z^{291d+32}\le N\), \(e^4\le Z\), the remainder can be absorbed within an interval of length \(N\). [Band bound](BunyakovskyBrunBands.lean) · [Euler product](BunyakovskySieveProduct.lean) · [Remainder estimate](BunyakovskySieveBudget.lean)

Taking a maximal admissible level gives \(N<Z^{2(291d+32)}\). The translated progression injects the survivors into \((X,2X]\). The coefficient bound \(|f(n)|\le(\sum_i |f_i|)n^d\) then converts roughness into a bound on the total number of factors. Applying the result to the product polynomial gives the family theorem with total degree \(d\). [Level selection](BunyakovskyCutoffLevels.lean) · [Original inputs](BunyakovskyDyadicTransfer.lean) · [Coefficient bound](BunyakovskyPolynomialHeight.lean)

## Replay

The independent Lean 4.33.1 replay rebuilt 28 modules from frozen sources and checked 47 fully qualified axiom reports, including all 20 new theorems. Every report used a subset of `propext`, `Classical.choice` and `Quot.sound`. The declarations are in `Bunyakovsky.AlmostPrimeValues`. Run the [notebook replay script](../../../scripts/replay-research) on `BunyakovskySimultaneousValues` in the pinned Lake environment.
