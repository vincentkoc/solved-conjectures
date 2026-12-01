# Four times the double logarithm in factorial deficits

Let \(A_p=\{j!\bmod p:1\le j<p\}\), \(D(p)=p-1-|A_p|\), and \(T(x)=\log\log x\). For every \(\varepsilon>0\) there are arbitrarily large primes \(p\) with
\[
  4T(p)\le D(p)\,[\log T(p)-\log\log T(p)+\log16-3+\varepsilon].
\]
For every \(\varepsilon>0\) there is also a \(\gamma>0\) such that, for every sufficiently large \(X\), at least \(\exp(\exp(\gamma T(X)/\log T(X)))\) primes \(p\le X\) satisfy the displayed inequality with \(T(X)\) on both sides and \(D(p)\) as before. This is an absolute count of primes. The unrestricted limit of \(|A_p|/p\) remains open. [Cofinal theorem](Erdos478FourfoldDeficitWindows.lean) · [Count below every cutoff](Erdos478FourfoldFactorialDeficit.lean) · [Pinned conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## A finite bound for simultaneous splitting

Put \(E_n=\prod_{i=1}^n 2^i i!\). For each \(n\ge1\), a prime
\[
 p\le 2^{(2n+4)^{18}E_n}
\]
splits the product of the even gap polynomials of lengths \(2,4,\dots,2n\) with distinct roots. Its factorial deficit is at least \(n(n+1)\). More generally, for every integer \(L\ge0\) there are more than \(2^L\) such primes through \(2^{(2n+4)^{19}E_n(L+1)}\). The exponent in the earlier counting ceiling was the square of this exponent. The new ceiling doubles the previously formalized leading coefficient from two to four. [Finite prime bound](Erdos478LinearSchurBitLengths.lean) · [Many splitting primes](Erdos478ReflectedLinearCeiling.lean) · [Earlier reflected-orbit bound](https://github.com/vincentkoc/solved-conjectures/pull/757)

For a monic integral polynomial \(g\) of degree \(d\), take \(N\) consecutive inputs and fix a prime \(q\). Remove at most \(d\) inputs. On the remainder all values are nonzero, and the sum of their \(q\)-adic valuations is at most \(2d\,v_q(N!)\). Choose a pivot \(a\) where \(g(a)=0\) if possible, otherwise where \(v_q(g(a))\) is maximal. The polynomial \((g(X)-g(a))/(X-a)\) is monic of degree \(d-1\). Distances from the pivot contribute at most one copy of \(v_q(N!)\) on each side. Iteration proves the estimate even for arbitrary subcollections disjoint from the removed inputs. [Pivot](Erdos478PrimePowerPivotRows.lean) · [Valuation bound](Erdos478DividedDifferencePrimeMass.lean)

If \(B>0\) is an integer to be avoided, let \(Q\) be its prime divisors and take \(N=2(d|Q|+1)\). Removing the exceptional inputs for every \(q\in Q\) retains at least \(N-d|Q|\) inputs. If their values were all \(Q\)-smooth, their product in absolute value would divide \((N!)^{2d}\). Choose the inputs sufficiently far to the right of the roots to contradict that bound. If all complex roots have modulus at most \(U\) and \(d>0\), the proof finds a prime outside \(Q\) at which \(g\) has a root, bounded by
\[
  \bigl(2U+2[2(d\lfloor\log_2B\rfloor+1)+1]^5\bigr)^d .
\]
Applying this estimate at the actual degree of the reflected resolvent gives the improved factorial bound. [Smooth products](Erdos478PolynomialValueExclusions.lean) · [Excluded primes](Erdos478ExcludedRootPrimeMethod.lean) · [Logarithmic comparison](Erdos478FourfoldLogarithmicScale.lean)

Banks, Luca, Shparlinski and Stichtenoth established the subsequence scale \(\log\log p/\log\log\log p\). Klurman and Munsch established a prime-mean lower bound at that scale. Maynard and Rudnick studied large prime divisors and least common multiples for values of a fixed irreducible polynomial. Here the degree, root bound and excluded primes vary with the factorial gaps. The improvement claimed is over the notebook's explicit ceiling and coefficient. [Banks et al.](https://journals.tubitak.gov.tr/math/vol29/iss2/6/) · [Klurman and Munsch](https://doi.org/10.5802/jtnb.974) · [Maynard and Rudnick](https://www.rivmat.unipr.it/vols/2021-12-1/08-maynard.html)

## Replay

From the pinned Formal Conjectures Lake environment, pass `Erdos478FourfoldFactorialDeficit` to the notebook's `scripts/replay-research`. Lean 4.33.1 rebuilt the full 60-module notebook dependency graph with 76 import edges, then ran a separate kernel check on each object. All 11 new objects matched their development copies. The development and independent audits agreed on all 46 new declarations, 15 prior declarations and 15 typed comparison tests. Each new result uses only the standard axioms. The canonical host retains its placeholder in the separate comparison.
