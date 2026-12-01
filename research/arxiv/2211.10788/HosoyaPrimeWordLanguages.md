# Prime values and prime-free rows in the determinant Hosoya triangle

Ching, Flórez, Luca, Mukherjee and Saunders ask three infinitude questions in section 5. They concern the two sums of Fibonacci and Lucas numbers with neighboring indices, prime entries anywhere in the triangle, and prime-free rows with index different from 1 modulo 3. The Lean results below give equivalent statements for each question. Each infinitude question remains open. [Paper, section 5](https://arxiv.org/pdf/2211.10788#page=12)

For the whole prime values on each diagonal, the remaining analytic question is whether a particular quadratic irrational admits infinitely many approximations with prime denominator $p$ and $p\,\mathrm{dist}(p\theta,\mathbb Z)<2$. The language and square criteria below give exact tests for the other two questions without a search over triangle entries.

## Reading the digits of a prime

Write the unique Zeckendorf representation using Fibonacci places from largest to smallest, with the last bit at $F_2=1$. For every integer $p\ge100$, the upper sum $F_n+L_{n+1}$ takes value $p$ exactly when its occupied places are `[b+5,b]` for a $b\ge2$. The lower sum $F_n+L_{n-1}$ takes value $p$ exactly when the occupied places are `[b+5,b+3,b]`. The lower sequence starts at $n=1$, giving 3. The threshold affects only the termwise comparisons. `upstream_iff_prime_digit_pairs` and `lower_paper_iff_prime_digit_triples` give the exact prime-value infinitude equivalences. The former has the same upper-diagonal predicate as DeepMind. [Pinned Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

For every $p\ge13$, the triangle contains $p$ exactly when its digit string matches the following regular expression. Here `*` means zero or more repetitions and `|` means union.

```text
10* | (1000)*(1010* | 1000010* | 1000 | 10001 | 100100)
```

The first alternative gives the boundary Fibonacci numbers. Every interior string has a unique row determined by its length plus one. Moving two columns inward and four rows down adds $F_{r+4}$ to the original cell in row $r$, prefixing the digits `1000`. Removing this block terminates in one of the five listed tails. The proof constructs a physical cell for every accepted word. For example, 37 has occupied places `[9,4]`, hence word `10000100` and row 9.

The declaration `paper_triangle_primes_iff_regular` restricts this language to prime values. The declaration `paper_prime_free_iff_regular` asks for arbitrarily large $r\not\equiv1\pmod3$ for which the boundary $F_{r-1}$ and every interior word of length $r-1$ have nonprime values.

## An integer-square criterion

In a row $r\ge6$, an integer $p$ occurs if and only if it equals $F_{r-1}$, or it lies strictly between $F_r$ and $F_{r+1}$ and the following integer is a square.

$$
5\big((L_{r+2}-5p)^2-16(-1)^{r+1}\big).
$$

Reflect a cell into the left half of its row. Its displacement $L_{r+2}-5p$ is a signed double Lucas number. In the reverse direction, descent on the Lucas–Fibonacci norm equation recovers a Lucas index. The interval fixes its range and a congruence modulo 5 supplies the required sign. For any $p\ge13$, first find the largest $b$ with $F_b\le p$. A Fibonacci value belongs to row $b+1$. Otherwise $b$ is the only possible row and a single square test decides membership. The declarations `row_iff_square`, `all_rows_iff_test`, `paper_triangle_primes_iff` and `paper_prime_free_iff_gap` formalize these criteria.

## Prime denominators for the two diagonals

Let $U_n=F_n+L_{n+1}$ be the upper value in the canonical statement and $V_n=7F_n-U_n$ its lower neighbor (at the common physical indices $n\ge2$). Put $\alpha=(7-\sqrt5)/22$ and $\beta=(7+\sqrt5)/22$. For either slope let $e_\theta(p)=p\operatorname{dist}(p\theta,\mathbb Z)$ and take $L_\theta=\liminf_{p\to\infty,\ p\ \mathrm{prime}}e_\theta(p)$ in the extended nonnegative reals. The denominator runs through all primes. [Published questions, §5](https://arxiv.org/pdf/2211.10788#page=12) · [Pinned upper-diagonal declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

For primes $p\ge22$, $e_\alpha(p)<2$ is equivalent to $p$ being a whole upper value. The same equivalence holds for $e_\beta$ and the lower values. For either slope, infinitely many prime values on its diagonal are equivalent to $L_\theta=1/\sqrt5$, and also to $L_\theta<\sqrt5$. Finitely many imply $L_\theta\ge\sqrt5$, allowing infinity. These equivalences leave both infinitude questions open. [Pointwise test](HosoyaPrimeNearestNumerators.lean) · [Liminf criterion](HosoyaPrimeHurwitzCriterion.lean)

The nearest numerator $a$ gives an odd norm $Q=11a^2-7pa+p^2$. Modulo five it is a square, so $|Q|=1$ or $|Q|\ge5$. The identity $(22a-7p)^2-5p^2=44Q$ and the two oriented Pell orbits identify the unit norms with the diagonal values. Writing $e=e_\theta(p)$, the error in replacing $|Q|$ by $\sqrt5\,e$ is at most $11(e/p)^2$. This gives the gap, including when the scores are unbounded. [Norm and orientations](HosoyaPrimeApproximationForm.lean) · [Error bounds](HosoyaPrimeApproximationError.lean) · [Gap](HosoyaPrimeApproximationGap.lean)

There is another same-index prime pair beyond $n=6$ exactly when there is a prime $p\ge22$ with $e_\beta(p)<2$ for which the nearest integer to $(27+7\sqrt5)p/22$ is prime. This uses the same lower value $p=V_n$ to recover $F_n$ and hence $U_n$. Existence of a third pair remains open. [Paper, neighboring pairs](https://arxiv.org/pdf/2211.10788#page=3) · [Companion theorem](HosoyaPrimeBeattyCompanion.lean)

## Which indices can give a third prime pair?

For physical index $n>6$, **both neighboring values are prime exactly when**
$$
n\bmod 360\in\{0,90,270\}
\quad\text{and}\quad
11F_n^2-1\text{ has exactly two prime factors counted with multiplicity.}
$$
In particular $90\mid n$. For indices $n\ge2$ with $5\nmid n$, the authors’ pairs at $n=2$ and $n=6$ are the only ones. The three surviving classes occupy $1/120$ of all indices. Existence of a third pair within them remains open. [Paper, neighboring pairs](https://arxiv.org/pdf/2211.10788#page=3) · [Index classification](HosoyaThirdPairIndexClasses.lean)

The earlier semiprime test leaves three residues modulo 24. Adjoining the primes 5, 19 and 181 to the previous divisors 2, 3 and 7 gives a product of 722,190. Modulo that product the Fibonacci pair returns to $(0,1)$ after 720 steps. Direct evaluation over the period leaves exactly the three classes above modulo 360. At the possible indices beyond 6, both diagonal terms exceed 181, so any of these divisors makes its term composite. On the surviving even indices the product of the two terms is $11F_n^2-1$. [Earlier semiprime criterion](NeighboringPrimePairs.md)

## Verification

Lean 4.33.1 rebuilt each comparison in a clean notebook. Each dependency closure was then replayed by the kernel. The host-source audit checked 282 recursively resolved Formal Conjectures sources at the pinned revision and 1,410 compiler object parts per comparison.

| Comparison | Replayed modules | Named declarations audited | Printed axiom reports | Axiom-free reports |
| --- | ---: | ---: | ---: | ---: |
| [Zeckendorf words and row tests](HosoyaPaperPrimeLanguageComparison.lean) | 30 | 322 | 374 | 69 |
| [Approximation by prime denominators](HosoyaPrimeApproximationComparison.lean) | 12 | 106 | 128 | 8 |
| [Third-pair index classes](HosoyaThirdPairIndexComparison.lean) | 3 | 41 | 49 | 4 |

A joint audit checked declaration ownership and axiom dependencies for all 454 declarations in the 26 new proof modules. Every reported dependency was among `propext`, `Classical.choice` and `Quot.sound`.

Independent integer checks covered 2,178,275 integers in Fibonacci gaps, 7,620 interior cells, all 46,355 integers from 13 through $F_{24}-1$, and 117 paired diagonal patterns. A second calculation tested both approximation criteria at every prime from 22 through one million, including nine upper hits and five lower hits, and checked 1,493 same-index recoveries. A third calculation reproduced the six surviving residues over a 720-step return. The earlier row-scarcity theorem counts possible columns along selected rows. [Earlier result](https://github.com/vincentkoc/solved-conjectures/pull/1340)

The live DeepMind statement matched its pinned blob. Checks of the DeepMind issue and merged statement PR, the Left to Solve solved list, Open Math Agents and the notebook identified the upper-diagonal statement and the earlier semiprime restriction cited above. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaPaperPrimeLanguageComparison HosoyaPrimeApproximationComparison HosoyaThirdPairIndexComparison)
~~~

Codex assisted with the formalization.
