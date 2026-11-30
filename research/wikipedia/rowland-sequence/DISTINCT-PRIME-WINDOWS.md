# Distinct prime increments in Rowland’s sequence

Let $d(n)=a(n)-a(n-1)$ for the original sequence $a(1)=7$, $a(n)=a(n-1)+\gcd(n,a(n-1))$. Write $D(A,K)$ for the number of distinct primes occurring as $d(n)$ with $A<n\le K$. For all integers $A\ge3$, $K\ge2$,
$$
D(A,K)>\frac{\log(\log K/\log(2A+1))}{\log 2}-1 .
$$
In integer form, $D(A,K)\ge j$ whenever $K\ge(2A+1)^{2^j}$. In the shorter window ending at $K=2A+B\#-2$, some prime increment exceeds $B$, where $B\#$ is the product of all primes through $B$. In particular $2A+4^B\le K+2$ suffices. These are unconditional statements about the pinned sequence. They leave open whether **every** odd prime occurs. [Instantiated theorems](RowlandQuantitativePublished.lean.in) · [Logarithmic count](RowlandLogarithmicCount.lean) · [Pinned conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/RowlandSequence.lean)

## A barrier in the original recurrence

Set $x_n=a(n)-n-1$. For $n\ge3$ one has $n+1\le x_n\le 2n-1$. The next increment $g=d(n+1)=\gcd(n+1,x_n)$ divides $x_n$, and $x_{n+1}=x_n+g-1$. Thus the half-open interval $(x_n,x_{n+1}]$ contains no multiple of $g$. If every increment in $(A,K]$ divided a positive integer $M$, the first multiple of $M$ above $x_A$ would stay above $x_K$. This gives $K+1\le x_K<x_A+M\le2A-1+M$. Hence $2A+M\le K+2$ forces an increment that does not divide $M$. Rowland’s one-or-prime theorem makes this increment prime. Taking $M=B\#$ gives the prime-size bound. [Original recurrence and coordinate bounds](RowlandWindowCoordinates.lean) · [Divisibility barrier](RowlandWindowDivisibility.lean) · [Prime windows](RowlandPrimeWindows.lean)

For the distinct-count bound, take $M=P$, the product of the prime values already selected. The next selected prime $p$ is different from all of them, and $p\le n$ at its witnessing index. If $P+2A\le T$, the preceding argument finds $p$ by index $T$ and $Pp+2A\le T^2$. Starting from $T=2A+1$ and squaring gives the displayed horizon. [Prime selection and cardinality](RowlandDistinctPrimeCount.lean)

## Earlier results and replay

Eric Rowland proved that every increment at $n\ge2$ is one or prime. Fernando Chamizo, Dulcinea Raboso and Serafín Ruiz-Cabello proved infinitude of the distinct prime increments in Proposition 3.2 by crossing a primorial in the compressed sequence. The translated estimates above quantify that crossing directly in the original physical indices and allow the modulus to use just the primes observed. The OMA reduction of the all-odd-primes conjecture splits off small witnesses through 13. [Rowland](https://cs.uwaterloo.ca/journals/JIS/VOL11/Rowland/rowland21.pdf) · [Chamizo, Raboso and Ruiz-Cabello](https://doi.org/10.37236/2006) · [Small-prime reduction](https://github.com/lefttosolve2/open-math-agents/pull/70134)

The ordinary notebook modules take the exact pinned one-or-prime statement as an argument. The supplemental comparison supplies Vu Bui’s published proof. With `runner` the path to this notebook’s `scripts/replay-research`, run the following in the pinned Formal Conjectures Lake environment. [Published proof at the audited revision](https://github.com/lefttosolve2/open-math-agents/blob/6dee6b302417f15d36db9ed96b6db09681cba2b9/proofs/RowlandSequence.rowland_diff_eq_one_or_prime.lean)

```sh
lake env python3 "$runner" RowlandLogarithmicCount
```

For the supplemental comparison, put the published proof in a scratch directory as `RowlandPublishedSolution.lean` and copy `RowlandQuantitativePublished.lean.in` there as `RowlandQuantitativePublished.lean`. With the rebuilt notebook objects and scratch directory on `LEAN_PATH`, compile both files in that order. The independent replay rebuilt eight modules, including the pinned DeepMind source, the external proof and the comparison. All 17 named reports use only `propext`, `Classical.choice` and `Quot.sound`.
