# Reflected root orbits and missing factorial residues

Write $A_p=\{j!\bmod p:1\le j<p\}$ and $F_p=p-1-|A_p|$. For every $\varepsilon>0$ there is a $\gamma>0$ such that, for every sufficiently large integer $X$, at least
$$
 \exp\!\left(\exp\!\left(\gamma\frac{T}{\log T}\right)\right),
 \qquad T=\log\log X,
$$
primes $p\le X$ satisfy
$$
 2T\le F_p\bigl(\log T-\log\log T+\log 8-3+\varepsilon\bigr).
$$
There are also arbitrarily large primes satisfying the same inequality with $T=\log\log p$. The earlier notebook subsequence had $\log 32$ in place of $\log 8-3$. Its earlier every-cutoff count used the larger denominator $\log T$ and admitted a larger counting rate. The proof below strengthens the deficit threshold and gives the associated count. [Every-cutoff theorem](Erdos478ReflectedCanonicalAbundance.lean) · [Individual-prime theorem](Erdos478AbundantReflectedDeficit.lean) · [Earlier subsequence](DoubledFactorialDeficit.md) · [Earlier count](CompleteDeficitTradeoff.md)

## The finite construction

For $n\ge1$ put $Q=n(n+1)$ and $E_n=\prod_{i=1}^n 2^i i!$. There is a prime
$$
 p\le 2^{(2n+4)^{34}E_n^2}
$$
at which the product of all the falling-factorial polynomials $f_{2i}(x)=x(x-1)\cdots(x-2i+1)-1$ for $1\le i\le n$ splits into distinct linear factors. Their $Q$ distinct roots give $Q$ distinct upper endpoints of factorial collisions. Thus $|A_p|+Q\le p-1$. More generally, for each $L\ge0$, more than $2^L$ primes through $2^{(2n+4)^{38}E_n^2(L+1)^2}$ have this same complete, separable splitting. A direct small example is $n=3$, $p=1409$, where the twelve endpoints are distinct and $F_p=488$. [Single-prime ceiling](Erdos478OrbitDeficitCeiling.lean) · [Multiplicity](Erdos478ManyReflectedWitnesses.lean) · [Collision endpoints](Erdos478DisjointGapFamilies.lean)

Reflection $x\mapsto 2i-1-x$ partitions the complex roots of $f_{2i}$ into $i$ pairs. Each Galois conjugation permutes these pairs and chooses one orientation for each pair. Hence the conjugates of any integral weighted sum of the selected representatives occupy at most $E_n$ values. This bounds the degree of the **actual minimal polynomial** used to find a Schur prime. The larger polynomial of all possible words still supplies the separator and exceptional-prime bounds. Complete splitting follows by specialization and Frobenius. The argument only needs an upper bound on the degree. [Pair actions](Erdos478ReflectedRootActions.lean) · [Conjugate count](Erdos478ReflectedWordDegree.lean) · [Integral minimal polynomial](Erdos478IntegralPairOrbitDegree.lean) · [Prime-field factorization](Erdos478ReflectedPrimeFactorization.lean)

## The constant and the counting rate

The discrete factorial estimate gives
$$
4\log E_n\le 2Q\log 2+2(n+1)(n+2)\log(n+2)-3Q.
$$
Dividing the error by $Q$ shows that $76\log(2n+4)+4\log E_n\le Q(\log Q+2\log2-3+o(1))$. For $2T\le Q(\log Q+c)$, setting $s=2T/Q$ yields $s+\log s\le\log T+c+\log2$. Its inversion adds the term $-\log\log T+\log2+o(1)$ to the denominator. The resulting constant is $3\log2-3=\log8-3$. [Discrete factorial estimate](Erdos478OrbitLogCeiling.lean) · [Error estimate](Erdos478OrbitMassError.lean) · [Inversion](Erdos478LogarithmicInversion.lean)

For every fixed positive integer $d$, use $L=2^{\lfloor Q/d\rfloor}$. The extra cost in $2T/Q$ is at most $4\log 2/d+o(1)$. Passing to the next gap cutoff costs $o(1)$ more. For any lower bound on $n$, and every sufficiently large $X$, the proof finds one $n$ above that bound with more than $2^{2^{\lfloor Q/d\rfloor}}$ primes through $X$ splitting this common gap list. Choosing $d>8\log2/\varepsilon$ leaves enough slack for the displayed canonical inequality and gives $\gamma=1/(4d)$. [Cutoff bracket](Erdos478ReflectedCutoff.lean) · [Successor cost](Erdos478ReflectedCountCost.lean) · [Common witnesses](Erdos478AbundantReflectedDeficit.lean)

Banks, Luca, Shparlinski and Stichtenoth proved a subsequence bound with leading coefficient one. Klurman and Munsch give unconditional and GRH-conditional prime-mean estimates. The reflected-orbit construction uses the notebook's elementary Schur sieve. The assertion that $|A_p|/p$ tends to $1-1/e$ over all primes remains open. [Banks et al.](https://journals.tubitak.gov.tr/math/vol29/iss2/6/) · [Klurman and Munsch](https://www.numdam.org/item/10.5802/jtnb.974.pdf) · [Pinned conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

The DeepMind tracker and statement PR cover the density question. The OMA entries below are reductions of that question, and the Left to Solve solved index contained no matching entry at review. The claim here is the checked improvement on the notebook bounds. [Tracker](https://github.com/google-deepmind/formal-conjectures/issues/750) · [Statement](https://github.com/google-deepmind/formal-conjectures/pull/4078) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/issues/73139) · [OMA subgoal](https://github.com/lefttosolve2/open-math-agents/issues/90980) · [Left to Solve](https://lefttosolve.com/p/Erdos478.erdos_478)

## Verification

Lean 4.33.1 rebuilt all 51 notebook modules in a fresh directory against the pinned environment. Each object passed a separate kernel replay. The audit covered 36 public declarations from the 19 new modules, three earlier inputs, and six comparison fixtures. Every new declaration depends only on a subset of `propext`, `Classical.choice` and `Quot.sound`. The pinned statement was audited separately. [Notebook replay command](../../README.md#replay)
