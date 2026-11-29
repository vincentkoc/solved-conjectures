# Green 33 · how many near-covers can there be?

Let $G$ be any finite abelian group of order $N$. Give every $k$-element subset equal probability, and count ordinary sums, including $a+a$. For a hole allowance $h$ put
$$
D=\max\left(h,\ \max\left(0,\binom{k+1}{2}+h-N\right)\right).
$$
There is an absolute constant $K$ such that, for every $k>0$,
$$
 \#\{A: |A|=k,\ |G\setminus(A+A)|\le h\}
 \le [K(D/k+2)]^k,\qquad
 \Pr(|G\setminus(A+A)|\le h)\le [K(D+2k)/N]^k.
$$
The same $K$ works for all orders, cardinalities and error budgets. The count distinguishes every actual subset, including its translates. Linear dependence on an unrestricted budget is necessary already for singletons. A group of order $C+1$ has $C+1$ one-point seeds with exactly $C$ holes and zero excess. In the probability statement with $k>N$ the Lean definition gives zero. The estimate can be capped at one whenever the displayed upper bound is larger. [Finite subset count](Green33UniformDefectCount.lean) · [Uniform probability](Green33AdaptiveNearCovers.lean)

For $1\le k\le N$, the bound also applies to $k$ ordered draws that may repeat. If each successive label, conditional on the preceding labels, has every atom of mass at most $a$, the probability of at most $h$ missing sums is at most $[K(D+2k)a]^k$. The proof only uses the pointwise product bound on complete words. In particular, at critical size and $h=o(N)$, sampling each next label uniformly from any history-dependent pool of at least $\beta N$ choices, for fixed $\beta>0$, gives probability at most $c^k$ eventually for every $c>0$. [Ordered draws and bounded input weights](Green33AdaptiveNearCovers.lean)

Choosing one point from each of $k$ pairwise disjoint labelled pools costs no factor of $k!$, since the output set identifies the point in each pool. If every pool has at least $b>0$ labels, independent uniform draws have success probability at most $[K(D/k+2)/b]^k$. For any injective construction with $b^k$ possible output sets, guaranteeing that every output qualifies forces $b\le K(D/k+2)$. This allows arbitrary encodings and includes choices from disjoint pools. Thus at critical size a partition into pools of size at least $\beta N/k$ still gives superexponentially small success probability for near-full coverage. In the linear error window it suffices that the smallest pool grows. [Disjoint pool bound](Green33AdaptiveNearCovers.lean)

## The linear error window

Write $e=\binom{k+1}{2}-|A+A|$ for the excess of unordered pairs and $h_A=N-|A+A|$ for the number of holes. If both are at most $Ck$, the absolute number of qualifying sets is at most $[K(C+1)]^k$. Moreover, for fixed $C$ and all sufficiently large $k$, the explicit base $1296\cdot67(4C+1)\exp(5)$ suffices. The threshold is uniform over $G$. If any chosen subfamily of those sets is nonempty, its probability $P$ satisfies
$$
 [1/(\exp(1)k)]^k\le P\le[4\cdot1296\cdot67(4C+1)\exp(5)/k]^k .
$$
Consequently $\log P/(k\log k)\to-1$ on every growing sequence where the subfamily is eventually nonempty. This includes the event of an exact ordinary basis under the single extra condition $\binom{k+1}{2}\le N+Ck$. [Linear defect count](Green33UniformDefectCount.lean) · [Finite frequency](Green33LinearDefectFrequency.lean) · [Sharp logarithmic rate](Green33LinearDefectFrequency.lean)

A growing cyclic sequence with both linear budgets would imply the pinned Green 33 statement. Indeed $2N=k^2+k+2h_A-2e$ forces $k/\sqrt N\to\sqrt2$ and $h_A/N\to0$. The earlier approximate-cover reduction then supplies the required exact covers, potentially at new orders. Green's actual question asks whether the critical ratio is attainable and imposes no linear defect budget. Existence in either window remains open. [Cyclic implication](Green33LinearDefectEndpoint.lean) · [Exact pinned predicate](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean) · [Approximate-cover reduction](Green33ApproximateCovers.lean)

## Counting the extensions of a prefix

For a qualifying set $A$ and any $s$-element subset $S\subseteq A$, let $B_0=S+S$. Every pair using a point outside $S$ and landing in $B_0$ consumes excess, with at most two ordered incidences per excess pair. The total deviation of ordered multiplicities from two is bounded by $2e+k+2h_A$. This controls the variance of the number of translates of a point into $B_0$. Sampling anchors from $A$ therefore leaves a small ambient container for most of the missing suffix. The same list of anchors controls its size and the number of exceptions. [Mixing and deviation](Green33CoverCountingGeometry.lean) · [Prefix containers](Green33DefectContainers.lean)

Let $P(r)$ count all injective ordered prefixes of length $r$ extendible to a qualifying set, and set $s=\lfloor r/2\rfloor$, $b=r-s$. With $B=4C+1$, the intermediate container has size at most $67Bk^5/s^4$. Encoding an exceptional suffix letter costs the ratio of ambient order to container size. Choose the least $u$ with $k\le B u^{16}$. Above a fixed threshold in $u$, taking $u^8$ anchors pays for all choices and exceptions at every step with $s\ge B u^{15}$. Thus
$$
 P(r)s^{4b}\le P(s)(8\cdot67 Bk^5)^b .
$$
Multiplying by $(r!)^4$ cancels the factor $s^{4b}$, since $r!/s!\le(3s)^b$. At $r=k$ each qualifying set supplies $k!$ orderings, and $k^k/k!\le\exp(k)$ absorbs the remaining factorial. The small relative scales use the elementary binomial estimate with $N\le(k+C)k$. This is what makes the counting constant independent of $C$. [Relative scales](Green33DefectScales.lean) · [Weighted prefix count](Green33UniformDefectCount.lean) · [Factorial induction](Green33DefectPrefixCounting.lean) · [Uniform transition between the cases](Green33UniformDefectCount.lean)

## Prior work and checks

Balogh and Li count integer sets with a bounded number of Sidon quadruples, obtaining $2^{\Theta(\sqrt n)}$ for at most $n/\log^5 n$ quadruples in $[n]$. Here a sum represented by $m$ unordered pairs costs $m-1$ units of excess, while it can give $\binom m2$ collisions. The theorem also controls missing residues and applies to finite abelian groups with arbitrary torsion. Sándor and Godbole et al. study probabilistic additive basis thresholds. The earlier notebook estimate gives qualitative rarity at optimal size and the equivalence at Graham–Sloane maximal orders. [Balogh–Li](https://arxiv.org/abs/1803.00659) · [Sándor](https://math.bme.hu/~csandor/Publications/randomadditivebases3.pdf) · [Godbole et al.](https://arxiv.org/abs/1110.1745) · [Previous counting theorem](UNRESTRICTED-RARITY.md)

A separate enumeration checked 44,067 subsets in cyclic and noncyclic groups, including the identity $k^2+2k-2N+4h_A=2e+k+2h_A$. Among the 8,008 six-subsets in each group of order sixteen tested, exactly 448 are bases in $(\mathbb Z/2)^4$ and 128 in $(\mathbb Z/4)^2$. With the joint budget $e,h_A\le6$ the counts are 448 and 192 respectively. Enumeration illustrates the diagonal convention and the distinction between the two errors. The proofs apply at every group order. [Replay instructions](../README.md#replay)

Lean 4.33.1 compiled and independently kernel-replayed 25 notebook modules. A separate audit checked all 43 public declarations and the literal implication against the pinned source. The declaration comparison uses positive cyclic orders, ordinary sums and the frequent quantifier in the cited DeepMind source. The live duplicate check covered the DeepMind issue and statement PR, Left to Solve, Open Math Agents and the personal notebook. Codex assisted with the formalization. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [Left to Solve](https://lefttosolve.com/api/problems/Green33.green_33) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/issues?q=%22Green33%22+%22linear+defect%22)
