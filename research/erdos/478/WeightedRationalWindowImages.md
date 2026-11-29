# Joint images of factorial windows at rational fractions of a prime

For a reduced fraction $0<m<q<p$, start at $s=\lfloor mp/q\rfloor$ and take the $h+1$ factorial residues with indices $s,\ldots,s+h<p$. A multiplier $c\ne0\bmod p$ gives the set $F_{s,h,c}=\{c(s+i)!\bmod p:0\le i\le h\}$. Fix a prime $\ell$ and a positive integer $v$, and allow all denominators with $v_\ell(q)=v$. [Rational starts](Erdos478RationalAnchorFloors.lean) · [scaled images](Erdos478ScaledFactorialWindows.lean)

Let $\alpha,\beta,\gamma\ge0$ and $e=4\alpha+3\beta+2\gamma<1$. Put $Q=\lfloor p^\alpha\rfloor$ and $H=\lfloor p^\beta\rfloor$. On a single set of primes of ordinary relative density one, all the following bounds hold at once. The valuation class, the selected fractions of denominator at most $Q$, the multipliers and the valid spans up to $H$ may vary with $p$. If $e>0$, at most $(1+72/e)X^e+1$ primes through any integer $X\ge2$ are excluded. [Exceptional count and density](Erdos478SparseWindowPrimeCounts.lean) · [simultaneous estimates](Erdos478SimultaneousWeightedWindows.lean)

* Two windows of spans $h,k$ with different anchors or different multipliers have at most $1+\max(h,k)p^{-\gamma}$ common values.
* Choose $M$ distinct anchors with one arbitrary nonzero multiplier per anchor and a common span $h$. If their union has size $D$, then
  \[
       M(h+1)-D\ \le\ M^2+Mh\,p^{-\gamma}.
  \]
  The same bound holds for unscaled natural residues `i.factorial % p` on the union of their original index intervals in `Finset.Ico 1 p`.
* At full span $H$, the missing share of the $M(H+1)$ indexed entries, for $M>0$, is at most $p^{2\alpha-\beta}+p^{-\gamma}$. It tends to zero when $2\alpha<\beta$ and $\gamma>0$. The formal inequality also covers the empty family. [Family estimate](Erdos478WeightedFamilyImages.lean) · [canonical image and vanishing envelope](Erdos478CanonicalWeightedWindowImages.lean)

For example, take $\alpha=1/40$, $\beta=1/4$ and $\gamma=1/20$. The missing share is at most $p^{-1/5}+p^{-1/20}$ outside at most $(1+1440/19)X^{19/20}+1$ primes. The earlier exact quotient theorem requires $4\alpha+5\beta<1$ and gives overlap at most one in that range. Its exponent here would be $27/20$. [Quarter-span specialization](Erdos478DenseQuarterWindows.lean) · [earlier exact quotient theorem](https://github.com/vincentkoc/solved-conjectures/pull/522)

## An explicit family with quadratically many starts

Set $n=\lfloor Q/4\rfloor$. Take $(2i+1)/(2(2j+1))$ for $0\le i\le j<n$ with $\gcd(2i+1,2j+1)=1$. All denominators are at most $Q$ and have $2$-adic valuation one. The starts are at most $p/2$. For $p\ge5$, $\alpha<1$ and $\beta\le1/2$, the construction gives $M\ge n^2/36$ distinct anchors, each with a valid full span. In the density-one example above this supplies a family of order $Q^2$ without any assumption on primes in short intervals. [Fraction count](Erdos478DenseReducedFractions.lean) · [actual anchors and their starts](Erdos478OddRationalCentres.lean) · [joint realization](Erdos478DenseQuarterWindows.lean)

In the square of $n^2$ odd pairs, a noncoprime pair has a common odd divisor $d\ge3$. At most $\lfloor 2n/d\rfloor^2$ pairs have that divisor. The reciprocal squares of the odd integers starting at three sum to at most $17/72$ on every finite prefix. Keep the $1/9$ term and bound each subsequent $(2j+1)^{-2}$ by $(4j)^{-1}-(4j+4)^{-1}$. At least $n^2/18$ ordered pairs survive, and at least half have $i\le j$. [Square-sum bound](Erdos478OddDivisorSquareSum.lean) · [primitive pairs](Erdos478DenseReducedFractions.lean)

## Why a single score controls the family

Write each oriented factorial quotient as its rational label from the earlier construction. Distinct labels in a fixed positive valuation class have distinct rational values. An accidental modular equality forces $p$ to divide their nonzero integer cross determinant $\Delta$. Write $r$ for the larger of the two spans. Each pair contributes $v_p(|\Delta|)/r^2$ to a universal score $W_p(Q,H)$ which includes all denominators, orientations and positive spans through the cutoff. The identity label has span zero and a pair with nonzero determinant has $r\ge1$. [Prior rational labels](RationalWindowQuotients.md) · [exact-span height](Erdos478ExactSpanDeterminants.lean)

For fixed positive span, at most $2Q^2H$ labels occur. At most $1+2Q^2Hr$ labels have span at most $r$, and $\log|\Delta|\le2r\log(2QH)$. Summation over the larger span and prime valuations gives, for every finite set $P$ of primes,
\[
 \sum_{p\in P}W_p(Q,H)\log p\le24Q^4H^3\log(2QH).
\]
Outside the exceptional primes, $\sqrt{W_p(Q,H)}\le p^{-\gamma}$. Two windows with $m$ distinct common residues yield $m(m-1)$ distinct determinant pairs by taking all directed pairs of common residues. [Span counts](Erdos478QuotientSpanLayers.lean) · [weighted budget](Erdos478WeightedAnchorBudget.lean) · [intersection charge](Erdos478WeightedWindowIntersections.lean)

For the family, choose one representative index for each distinct output. Assign each omitted index to the ordered pair consisting of its own window and its representative's window. If a pair of windows has $t$ omitted indices assigned to it, its $t(t-1)$ directed pairs inject into the determinant charges. The source quotient recovers its anchor and both source indices, so the injections remain disjoint across the whole family. Cauchy–Schwarz on the at most $M^2$ occupied or empty classes bounds the number of omitted indices by $M^2+Mh\sqrt{W_p(Q,H)}$. [Representative count](Erdos478ParallelImageFibres.lean) · [shared charge](Erdos478SharedFamilyCharge.lean)

## Scope and checks

The pinned Erdős conjecture asks for $|A_p|/p\to1-1/e$ over all primes and all indices $1\le i<p$. This result controls a prescribed union of short intervals on a density-one set of primes. Its deficit counts repeated indexed entries within that union. Grebennikov, Sagdeev, Semchankau and Vasilevskii prove lower bounds for factorial images modulo primes. Bourgain, Garaev, Konyagin and Shparlinski study multiplicative congruences with short-interval variables. Earlier notebook work covers the two endpoints and exact quotients across rational windows. Searches of the DeepMind and Open Math Agents trackers found no matching weighted family bound. Historical priority is unestablished. [DeepMind statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean) · [factorial images](https://doi.org/10.4171/rmi/1422) · [multiplicative congruences](https://arxiv.org/abs/1210.6429) · [two-ended windows](TwoEndedFactorialImages.md) · [Left to Solve](https://www.lefttosolve.com/p/Erdos478.erdos_478)

Direct integer enumeration at $p=1009$, $n=8$ and $h=19$ gives 25 anchors and 500 entries. Their unscaled union has 326 residues. Choosing the first representative of each value gives 652 directed certificates across the occupied classes. Each has a different ordered pair of rational labels and a nonzero determinant divisible by 1009. At $p=10007$, $n=14$, $h=30$, the 78 anchors give 2,060 distinct unscaled values among 2,418 entries and 978 such directed certificates. These finite checks use the stated box sizes independently of the power-cutoff example.

All eighteen new modules passed strict compilation on pinned Lean 4.33.1. Their independently compiled objects agreed byte for byte with the development objects. The exact-name kernel replay covers 43 notebook modules. One of the 74 public declarations is axiom-free. The audit checks all 74 against `propext`, `Classical.choice` and `Quot.sound`, and compares 21 source predicates, hypotheses or edge cases. From the pinned Lake environment replay `Erdos478DenseQuarterWindows` with the [notebook runner](../../../scripts/replay-research).
