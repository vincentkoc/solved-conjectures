# Coindex densities at every positive level

Let \(p>11\) be prime, let \(r_p\) be the rank of apparition of \(p\) in the Fibonacci sequence and put \(I_p=(p-(5/p))/r_p\). For every fixed positive integer \(n\), define
\[
 c_n=\begin{cases}2&20\mid n,\\1&\text{otherwise},\end{cases}\qquad
 d_n=\begin{cases}2&44\mid n\text{ or }110\mid n,\\1&\text{otherwise}.\end{cases}
\]
The ordinary density among rational primes of \(n\mid I_p\) is \(c_n/(n\varphi(n))\). Among those primes, the fraction for which \(11D_n(y)=27\) has a solution in \(\mathbb F_p\) tends to \(d_n/n\), where \(D_n\) is the Dickson polynomial of parameter one. The joint density is \(c_nd_n/(n^2\varphi(n))\). At level 20 only the source density doubles. At level 44 the conditional fraction is \(1/22\), and at level 110 it is \(1/55\). [All-level limits](HosoyaAllCoindexDensities.lean.in) · [Odd-level result and source fibres](CoindexDicksonRootCounts.md)

If \(n\mid I_p\) and \(p\) divides some \(F_s+L_{s+1}\), the target equation has a solution. Thus \(d_n/n\) is an upper bound for the limit superior of the fraction of actual sequence divisors within this coindex class. Equality for the test uses solvability at the single level \(n\). The pinned question asks whether infinitely many sequence **values** are prime and remains open. [Divisor implication](HosoyaCoindexSourceTests.lean) · [Pinned canonical problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

## Even levels

When \(4\mid n\) or \(5\mid n\), the coindex condition forces \(p\) to split in \(\mathbb Q(\sqrt5)\). On these primes the source test and the joint test are complete-splitting events in the respective fields. For the target, a split torus preimage with trace \(y\) gives precisely the Dickson equation. The two known field degrees give the factors \(c_n,d_n\). [Forced splitting](HosoyaCoindexForcedSplitting.lean) · [Trace and target power](HosoyaSplitDicksonPowers.lean) · [Splitting criteria](HosoyaCoindexSplitConductor.lean) · [Conductor factors](HosoyaCoindexConductorFactors.lean) · [Moree and Stevenhagen, Lemma 4.1](https://arxiv.org/pdf/math/9912253) · [Sanna, Lemma 3.5](https://iris.polito.it/retrieve/handle/11583/2984823/322b7d9f-cc05-4a41-b5c1-1ac9589729ad/temp.pdf)

The remaining even levels have the form \(2m\) with \(m\) odd and \(5\nmid m\). Doubling the source level requires \(-1\) to be square modulo \(p\). Doubling the joint level also requires \(11\) to be square. At odd conductor \(55m\), the imaginary sign is independent, and a unit equal to 2 modulo 5 and 1 modulo \(11m\) switches the other sign while preserving all measurements at \(m\). Consequently the source share is half the odd-level share and the joint share is one quarter. [Local doubling](HosoyaDoubleCoindexTests.lean) · [Quadratic flags](HosoyaOddQuadraticFrobenius.lean) · [Sign switch](HosoyaCoindexSignSwitch.lean) · [Finite average](HosoyaCoindexSignAverage.lean) · [Ordinary prime density](HosoyaDoubleCoindexShares.lean.in)

## Replay

An independent finite calculation tested 13 levels at all 176,297 primes from 13 through 2,400,000 and checked 949 cases by exhaustive Dickson evaluation over the prime field. At level 22 there were 419 split source primes and 393 inert source primes. Of these, 37 split primes and zero inert primes passed the target test. At level 44 all 211 source primes split and 12 passed the target test.

Set `FC` to the pinned Formal Conjectures checkout and `PORT_LEAN` to the pinned arithmetic-distribution port's Lean directory. The density proof uses the degree-one prime ideal theorem and the checked complete-splitting degree. [Pinned port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [Natural-density adapter](../../erdos/478/Erdos478NaturalDensity.lean.in)

~~~sh
(cd "$PORT_LEAN" && lake build \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree.NaturalDensity)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
for file in "$snapshot/research/arxiv/2211.10788/HosoyaAllCoindexDensities.lean" \
  "$snapshot/research/arxiv/2211.10788/HosoyaDoubleCoindexShares.lean" \
  "$snapshot/research/arxiv/2211.10788/HosoyaSplitCoindexShares.lean" \
  "$snapshot/research/arxiv/2211.10788/HosoyaCoindexOrdinaryLaw.lean" \
  "$snapshot/research/erdos/478/Erdos478NaturalDensity.lean"; do
  cp "$file.in" "$file"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"
  export LEAN_SRC_PATH="$1/vendor:$1/ported:$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaAllCoindexDensities
' sh "$PORT_LEAN" "$snapshot")
~~~

Lean 4.33.1 rebuilt and independently kernel-replayed 200 notebook modules. The audit named 45 declarations and produced 736 axiom reports, including three axiom-free reports. Every reported axiom was among `propext`, `Classical.choice` and `Quot.sound`. All 283 recursively compiler-resolved Formal Conjectures sources, including the top-level imports, matched the pin. The ordinary-density adapter used 197 verified external source and object receipts.

The live DeepMind sequence and conjecture matched their pinned source. The original issue and statement PR concern prime values. Searches of DeepMind and Open Math Agents issues and PRs returned unrelated number matches at 44 and 110. Among 26,840 Left to Solve records there was no match for the canonical problem. The earlier notebook result treats odd levels. This extension computes the corrections at every even level and includes the odd theorem as a special case. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Odd-level theorem](https://github.com/vincentkoc/solved-conjectures/pull/908)

Codex assisted with the formalization.