# Recovering the factorial image from short collision-free counts

For each prime \(p\), form the vector whose entry \(C_h\) counts the \(h\)-element subsets of \(\{1,\ldots,p-1\}\) with pairwise distinct factorial residues modulo \(p\). Put \(j=1+\lfloor\lfloor\log_2 p\rfloor/10\rfloor\). The entries through
\[
 R(p)=(24+20j)2^{3j}+1
\]
determine the **entire multiset of positive fiber sizes** of the factorial map. In particular they determine its number of distinct residues. This holds for every prime. The dyadic bracket gives \(R(p)=O(p^{3/10}\log p)\), and Lean proves \(R(p)^3/p\to0\). Entries beyond \(p-1\) are identically zero. [Observation scale](Erdos478SubcubeObservationScale.lean) · [Decoder](Erdos478FiniteProfileDecoder.lean)

The same statement holds on every interval \([a,a+N)\) with \(a,N>0\) and \(a+N\le p\). Any competing map on \(N\) elements with the same short vector has the same occupied histogram. For \(N\le2^{10j}\) the displayed cutoff with this \(j\) works, using the interval length alone. One may supply the exact survival probabilities instead. At \(h\le N\) the denominator is \(\binom Nh\). These inputs are exact rational statistics of all subsets. An empirical estimate from a single short sample carries different information. [Interval theorem](Erdos478FactorialProfileIntervals.lean)

## Why the short vector suffices

If the positive fiber sizes are \(m_y\), \(C_h\) is their \(h\)-th elementary symmetric function. Newton's identities turn the initial vector into the power sums of the same positive orders. For two candidate profiles let \(c_j\) be the difference of their counts of size-\(j\) fibers, and put \(w_j=jc_j\). Then their matching observations through order \(r\) imply \(\sum_j w_jP(j)=0\) for every polynomial of degree less than \(r\). The total variation of the integral weights is at most the two population sizes combined. [Newton identities for these observations](Erdos478InitialNewtonMoments.lean) · [Weighted polynomial moments](Erdos478PolynomialProfileMoments.lean)

Suppose \(a\) is the first discrepant positive size. For an integer \(s>0\), the polynomial
\[
 (2s+1)^{-1}U_{2s}\!\left(1-\frac{x-a}{s^2}\right)
\]
equals one at \(a\) and has absolute value at most \(1/2\) on the integers \(a<x\le a+s^2\). This follows from the sine identity for the Chebyshev polynomial of the second kind. Take its \(b\)-th power. For each larger occupied size \(h\) in either profile, multiply by \((h-x)/(h-a)\). These factors kill every remaining large term and have absolute value at most one on the small interval. If the combined population is less than \(2^b\), the absolute contribution from all later atoms is less than one. The first contribution has magnitude at least one by integrality. [Chebyshev bound](Erdos478ShortProfileChebyshev.lean) · [Exceptional factors](Erdos478UpperProfileFactors.lean) · [Separation](Erdos478IntegralProfileSeparator.lean)

Let \(V=\sum_y m_y(m_y-1)\) be the ordered equal-pair count. The first two observations determine \(V\), so the competing profile has the same energy. Each exceptional size consumes at least \(s^4\) ordered pairs in one of the two profiles. Thus \(r=L+2sb+1\) suffices whenever \(2V\le Ls^4\) and \(2N<2^b\). For factorials the Garaev–Luca–Shparlinski interval estimate gives \(V\le10N\lfloor\sqrt N\rfloor\) with the notebook's explicit constant. Take \(s=2^{3j}\), \(b=10j+2\), \(L=20s\). Borwein, Erdélyi and Kós study related bounds for high-order vanishing with constrained coefficients. The arithmetic inputs and Newton identities predate this argument. Historical priority for the concrete short factorial profile criterion is unestablished. [Energy budget](Erdos478ExceptionalFiberEnergies.lean) · [Uniqueness](Erdos478ShortMomentIdentifiability.lean) · [Dyadic specialization](Erdos478DyadicProfileRecovery.lean) · [Garaev, Luca and Shparlinski, Theorem 1](https://arxiv.org/abs/math/0403424) · [Borwein, Erdélyi and Kós](https://people.tamu.edu/~terdelyi/papers-online/zeros12_rev.pdf)

The finite decoder enumerates label maps on \(\operatorname{Fin}p\) and keeps the histograms compatible with the supplied vector. For the factorial vector its output consists of exactly one multiset. The cardinality of that multiset is the canonical image size. The construction gives an information bound on the sample sizes and makes no efficiency claim for the enumeration. Replacing the image size by this decoded cardinality yields a Lean-checked equivalence for the original prime filter and any proposed limiting constant, including \(1-1/e\). The convergence itself remains open. [Limit equivalence](Erdos478PrimeLimitFromShortProfiles.lean) · [Pinned Erdős 478](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## Replay

Use the focused notebook runner on `Erdos478PrimeLimitFromShortProfiles` in the pinned Formal Conjectures Lake environment. Lean 4.33.1 independently replayed 97 notebook modules with 124 direct imports. All 13 new Lean objects reproduced their development hashes. The 15 typed fixtures and two identical named axiom audits cover all 58 new declarations, 15 prior declarations, and the separately compared canonical host statement. Only the original conjecture carries its placeholder axiom.
