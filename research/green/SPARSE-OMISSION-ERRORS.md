# Sparse omission errors for small binary sumset roots

Let $G=\mathbb F_2^n$, $N=2^n$, and choose $D$ uniformly from the $d$-element subsets of $G\setminus\{0\}$. A candidate root $W\subseteq G$ represents a forbidden sum when it hits $D$, and misses an additional permitted sum when it fails to hit $G\setminus D$. For every constant $C$ there are positive constants $\gamma,\delta,\kappa$ such that, for all sufficiently large $n$ and every $d\le C\sqrt N$, the following event has probability at most $\exp(-\kappa\sqrt N)$. There exists a set $W$ satisfying all three bounds
\[
 |W|\le d+\gamma\sqrt N/(n+1),\qquad |D\cap(W+W)|\le\gamma\sqrt N/(n+1),
 \qquad |(G\setminus D)\setminus(W+W)|\le\delta\sqrt N.
\]
The quantifier over $W$ allows a choice made after seeing $D$. The conclusion also applies when $d$ is asymptotic to a positive constant times $\sqrt N$. [Asymmetric probability bound](asymmetric-omission-errors/Green51AsymmetricRootDistance.lean)

For a random candidate of size $s\le(C+1)\sqrt N$, a positive proportion of directions are missing in expectation. Counting candidates with only $O(\sqrt N)$ missing directions costs an exponential factor in $\sqrt N$ by fixed-size concentration. A candidate of size at most $d+e$ costs roughly $N^e$ more descriptions than a $d$-point omission mask. Recording the $e$ forbidden sums that it represents costs another factor of this size. Keeping $(n+1)e\le\gamma\sqrt N$ absorbs both factors. [Missing directions](asymmetric-omission-errors/Green51MaskVacancyMoment.lean) · [Concentration](asymmetric-omission-errors/Green51NearCompleteRootCount.lean) · [Uniform catalogue estimate](asymmetric-omission-errors/Green51AdaptiveRootDistance.lean)

The remaining discrepancies have a smaller set of possible locations. Given $W$, its missing set $F=(W+W)^c$ has size at most $d+f$. The mask is determined by $F\setminus D$ and $D\setminus F$. The first set costs at most $\sum_{i\le f}\binom{d+f}{i}$ choices, bounded by $\exp(Tf+(d+f)/T)$ for every real $T\ge1$. Choosing $T$ large and then $\delta$ small allows $f$ to be a fixed positive multiple of $\sqrt N$. The same proof bounds the probability of at most $e$ symmetric-difference errors. [Two error counts](asymmetric-omission-errors/Green51AsymmetricMaskCounts.lean) · [Binomial estimate](asymmetric-omission-errors/Green51WeightedDeletionBudget.lean)

Alon's sumset theorem gives representability for all masks in a smaller range. This result bounds the size and approximation errors of possible roots for typical masks. The laws for smaller prescribed masks and the original Green 51 affine-subspace question have different quantifiers. [Alon, §4](https://web.math.princeton.edu/~nalon/PDFS/sumset.pdf) · [Prescribed masks and minimum roots](SQUARED-LOGARITHMIC-OMISSION-BOUND.md) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Finite checks covered all 32,904 root-mask pairs in dimensions one through three, 81 singleton incidence counts, 324 catalogue inequalities and 3,996 weighted binomial estimates.

Independent qualification checked 347 notebook source hashes and 350 kernel objects. There were 0 prior dependency-closed receipts and 350 fresh checks, including both pinned host modules and the literal comparison. The 10 new modules matched independently compiled objects byte for byte. All 18 new declarations and 1217 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51AsymmetricRootDistance
~~~
