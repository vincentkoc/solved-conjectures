# The prime-tuples conjecture implies Moser's unbounded multiplicity conjecture

For every $k\ge1$ and every bound $B$, the qualitative prime-tuples conjecture gives an integer $N>B$ that is a sum of consecutive primes in each of the lengths $2,4,\ldots,2k$. Hence the limsup of the number of representations is infinite. This is a conditional answer to Moser's question 4 and to the literal prime-set variant of Erdős 358. Both questions remain open unconditionally. [Moser, *On the Sum of Consecutive Primes*, p. 161](https://doi.org/10.4153/CMB-1963-013-1) · [Erdős problem 358](https://www.erdosproblems.com/358)

The declaration `Erdos358Wheel.prime_set_of_prime_tuples` takes the type of `PrimeTuplesConjecture.prime_tuples_conjecture` as its hypothesis and returns the type of `Erdos358.erdos_358.variants.prime_set`. The former is the qualitative simultaneous-primes assertion for positive integer slopes and nonnegative constants. The latter counts ordered pairs of positive indices in the zero-based sequence of primes. All the constructed intervals start above the prime 2. [Pinned prime-tuples statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Paper/PrimeTuples.lean) · [Pinned Erdős 358 statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/358.lean) · [Direct reduction](Erdos358PrimeTuplesReduction.lean)

## The construction

Set $K=2k^2$, $W=K!$, and list the positive integers coprime to $W$ in increasing order as $o_0,o_1,\ldots$. For $1\le i\le k$ use slope $d_i=W\cdot(W/(2i))$. The quotient is integral. Set $b=W+o_k+1$. Apply the hypothesis to all $K$ forms
\[
   d_i(n+b)\pm o_j,\qquad 1\le i\le k,\quad 0\le j<k .
\]
Every constant is positive. For a prime $p\le K$ the slopes vanish modulo $p$ and all offsets are units. For $p>K$ every slope divides $W^2$, hence is a unit modulo $p$. Each form forbids one residue, and their total number is smaller than $p$. The tuple is admissible. [Admissibility](Erdos358WheelAdmissibility.lean) · [Simultaneous prime values](Erdos358SimultaneousWheelPrimes.lean)

Choose a parameter for which all the forms are prime. In the interval of radius $o_{i-1}$ around $C_i=d_i(n+b)$, all numbers greater than $W$ whose offsets share a factor with $W$ are composite. The prime points are exactly $C_i\pm o_0,\ldots,C_i\pm o_{i-1}$. They form a consecutive block of $2i$ primes. Each symmetric pair sums to $2C_i$, so every row has the same total $W^2(n+b)$. The hypothesis supplies arbitrarily large parameters. Distinct lengths supply distinct pairs of indices in the host predicate. [All surviving offsets](Erdos358WheelOffsets.lean) · [Exact block sum](Erdos358ConsecutiveWheelBlock.lean) · [Positive-index count](Erdos358PrimeIntervalIndices.lean)

For a small numerical illustration, $260400=130199+130201=65089+65099+65101+65111$. Both lists contain all primes between their endpoints. The example uses the same symmetric interval construction with wheel 210.

## Prior work and verification

Moser proved a first-moment estimate for the prime sequence and posed the limsup question. Tao proved logarithmically many representations for all sufficiently large integers for a specially constructed sequence. Oceanswave's Open Math Agents reduction rewrites the prime-set question as high difference multiplicity among prefix sums of odd primes. Its H1 proofs address the bridge from those multiplicities to the host limsup. The construction here supplies the actual consecutive blocks under the prime-tuples hypothesis and prescribes their lengths. [Moser](https://doi.org/10.4153/CMB-1963-013-1) · [Tao's construction](https://terrytao.wordpress.com/wp-content/uploads/2026/02/erdos-358-2.pdf) · [OMA prefix-difference reduction](https://github.com/lefttosolve2/open-math-agents/pull/88430) · [OMA H1 bridge](https://github.com/lefttosolve2/open-math-agents/pull/124554)

Lean 4.33.1 independently replayed six notebook modules and the two unmodified pinned host modules. All development and independently built object parts matched byte for byte. A joined audit checked 33 named notebook declarations against their actual importing modules. Their axiom lists are subsets of `propext`, `Classical.choice` and `Quot.sound`. The replay requalified 281 common host sources and 1,405 object parts. Receipt SHA-256 is `b524d9bf3280329815de17ca6ded9e384f2d02a0c4b3c69a061ebfafc5e4e09b`.

```sh
(cd "$FC" && lake env python3 "$runner" Erdos358PrimeTuplesReduction)
```
