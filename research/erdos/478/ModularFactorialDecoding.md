# Recovering factorial indices with an index residue

Let \(p\) be prime, and let \(I=[b,b+h)\) be any interval of positive integers with \(b+h\le p\). For a modulus \(m\), record two values for each \(n\in I\).
\[
  T_m(n)=(n!\bmod p,\;n\bmod m).
\]
Given this record, return the least index in \(I\) with that record. The number of errors is exactly
\[
  L_m=h-|T_m(I)|.
\]
Call a class \(a\bmod m\) ambiguous if two distinct indices of \(I\) in that class have the same factorial residue, and let \(B_m\) count the ambiguous classes. [Decoder](Erdos478ModularIndexRecovery.lean) · [Error count](Erdos478TypicalIndexModuli.lean)

Fix \(\varepsilon,\delta,\eta>0\). Once \(h\) is sufficiently large, the following hold for every such prime and interval and every integer \(M\) in the indicated range.

| Moduli considered | Exceptional moduli among \(M\le m<2M\) |
| --- | --- |
| \(M\ge h^{1/2+\varepsilon}\) | Fewer than \(\eta M\) have \(L_m\ge\delta h\). |
| \(M\ge h^{3/4+\varepsilon}\) | Fewer than \(\eta M\) have \(B_m\ge\delta m\). |

The second row concerns injectivity on each entire class. An individual ambiguous class can contain just one repeated pair. The first row counts indices where decoding fails, weighted by the actual class sizes. The same proof bounds the total errors by \(o(Mh)\) in the first range and the total number of ambiguous classes by \(o(M^2)\) in the second. Taking \(I=[1,p)\) gives exactly the positive factorial observations in the pinned Erdős 478. At \(m=1\) the number of lost records is \(p-1-|A_p|\) for the canonical unlabelled image \(A_p\). The conclusions above average over larger moduli and leave the conjectural limit \(|A_p|/p\to1-1/e\) open. [Exceptional moduli](Erdos478ExceptionalIndexModuli.lean) · [Positive-index specialization](Erdos478CanonicalIndexDecoding.lean) · [Pinned host](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## The finite budget

Let \(\mathcal R\) be the pairs \(i<j\) in \(I\) with the same factorial residue. A pair survives the additional observation precisely when \(m\mid j-i\). Thus for every finite set \(\mathcal M\) of moduli, the number of surviving pairs, summed over \(\mathcal M\), is exactly
\[
  \sum_{(i,j)\in\mathcal R}|\{m\in\mathcal M:m\mid j-i\}|.
\]
For each modulus, both the number of errors and the number of ambiguous classes are at most its number of surviving pairs. Since \(1\le j-i<h\), either statistic summed over \(\mathcal M\) is at most
\[
  5h\lfloor\sqrt h\rfloor\max_{1\le d<h}\tau(d),
\]
with maximum zero for an empty range. This holds for every \(h\ge1\). [Exact divisor sum](Erdos478ModulusCollisionSieve.lean) · [Finite budget](Erdos478FactorialIndexLossBudget.lean) · [Ambiguous classes](Erdos478AmbiguousModulusClasses.lean)

The equal-factorial pair bound \(O(h^{3/2})\) is classical. It follows from Theorem 1 with \(\ell=1\) and \(\lambda=0\) of Garaev, Luca and Shparlinski. For an explicit constant, the proof partitions \(I\) into buckets of width \(K\). Cauchy–Schwarz bounds ordered equal pairs by the number of buckets times the within-bucket ordered count. For each distance \(1\le d<K\), cancelling the first factorial gives a monic polynomial of degree \(d\), so there are at most \(d\) increasing pairs **across all buckets together**. Including the diagonal yields a bound of \((\lfloor h/K\rfloor+1)(h+K^2)\) for the ordered count. Taking \(K=\lfloor\sqrt h\rfloor+1\) gives the stated estimate for increasing pairs. [Garaev, Luca and Shparlinski](https://arxiv.org/abs/math/0403424) · [Finite energy argument](Erdos478BucketedFactorialEnergy.lean)

For a positive integer \(k\) the proof uses the explicit divisor estimate
\[
  \tau(d)^k\le (k!\,2^k)^{2^k}d\qquad(d\ge1).
\]
In the prime factorization of \(d\), a prime \(q\ge2^k\) pays for its factor \((e+1)^k\le q^e\). At a smaller prime, use \((e+1)^k\le k!\binom{e+k}{k}\le k!2^{e+k}\). This gives \(h^{3/2+o(1)}\) as a uniform upper bound on the summed budget. The notebook also contains a general real-exponent divisor bound. [Explicit integer estimate](Erdos478IndexGapDivisors.lean) · [Uniform budget](Erdos478FactorialDecodingScale.lean) · [Earlier divisor bound](../../arxiv/theta-sum/ThetaPointwiseOrders.lean)

## Examples and sources

An independent enumeration checked 9,988 positive windows at all primes through 61, including 34,475 increasing equal-factorial pairs. It tested the tagging identity and both budget inequalities in 116,776 window/modulus observations. For \(p=100003\) and \(I=[1,p)\), the modulus 317 gave 178 decoding errors in 139 ambiguous classes. At modulus 5624, there were 12 errors in 12 ambiguous classes. These counts use all 100,002 indices.

The earlier sparse-phase theorem fixes a single modulus and bounds classes of small image or entropy. Here the moduli vary, and the quantities counted are actual decoding errors and noninjective classes. The contribution is the exact divisor accounting and its two uniform thresholds applied to the classical factorial energy estimate. Historical priority for the resulting decoding bounds is unestablished. [Sparse phases](SparseFactorialPhases.md) · [Factorial images in intervals](https://doi.org/10.4171/RMI/1422)

The DeepMind issue and statement PR, the Left to Solve solved index and both Open Math Agents reductions were checked on 29 November 2026. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4078) · [Left to Solve](https://lefttosolve.com/api/solved) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/73139) · [OMA complement bridge](https://github.com/lefttosolve2/open-math-agents/pull/73610)

A clean Lean 4.33.1 replay rebuilt and checked all 82 notebook modules. The twelve new objects matched the development build byte for byte. The canonical host was built from its pinned source and replayed separately. The axiom audit covered 34 new declarations and four imported inputs. They use only standard Lean axioms. Ten fixtures checked the host statement, the unlabelled image at modulus one, the decoder, the finite budget, both asymptotic thresholds, the empty window and a finite example.

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to the notebook checkout and run the following command.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos478CanonicalIndexDecoding
```
