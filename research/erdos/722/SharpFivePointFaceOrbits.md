# A sharp cycle packing for every five-point Steiner pair design

Let $D$ be **any** Steiner system $S(2,5,v)$, choose any block $A$ and $x\in A$, and put $U=A\setminus\{x\}$. There is a permutation $g$ fixing $U$ pointwise and acting as one cycle on its complement. The $v-4$ systems $g^iD$ for $0\le i<v-4$ are mutually block-disjoint. Each contains a block extending the same four-point face $U$. In any block-disjoint family with this last property, the completing points must be distinct and outside $U$, so $v-4$ is optimal. The construction applies to the input design and to the specified face without any size threshold. [Generator and exact membership](Erdos722FiveFaceGenerator.lean) · [Universal packing](Erdos722FivePointFaceOrbits.lean) · [Completion bound](Erdos722MaximumFaceOrbits.lean)

The exact orders admitting such a design with a face are $v\ge5$ and $v\equiv1,5\pmod{20}$. At $v=5$ the identity gives one copy and at $v=21$ the construction gives 17. The pinned ordinary design predicate also holds vacuously at 0 and 1, where there is no block to mark. The existence direction uses the notebook's checked five-point design spectrum. [Exact face spectrum](Erdos722ExactFiveFaceSpectrum.lean) · [Ordinary spectrum](Erdos722FiveExactSpectrum.lean)

## Counting bad cyclic labellings

Write $N=v-4$ and label the $N$ free points by $\mathbb Z/N\mathbb Z$. To test a possible match, conjugate a nonzero shift $\tau$ by a random labelling. Let $P,Q$ be the two free subsets, each of size $\ell$, and put $h=|P\setminus Q|$. Once a bijection from $P$ to $Q$ has been fixed, the labels on the $h$ path heads determine the labels on $P\cup Q$ provided $\tau$ has no invariant nonempty subset of size at most $|P\cap Q|$. These head labels must be distinct, giving at most
$$
 \ell!\,N(N-1)\cdots(N-h+1)\,(N-h-\ell)!
$$
bad labellings. Dividing by $N!$ gives an upper bound $1/\binom{N-h}{\ell}\le1/\binom{N-\ell}{\ell}$ whenever $2\ell\le N$. Distinct blocks of a pair design intersect in at most one point, so the cycle condition holds for every nonzero shift. A self-match would force its order to divide the free-block size. The possible sizes are 1, 4 and 5, and $N\equiv1,17\pmod{20}$ is coprime to 20. [Injective assignments](Erdos722InjectiveMatchCounts.lean) · [Binomial bound](Erdos722BinomialMatchBound.lean) · [All nonzero differences](Erdos722FiveFaceUsableShifts.lean)

Blocks matching under a shift have the same intersection with $U$. Outside $A$, each such intersection is empty or a singleton. Each of the four singleton rows has $s=(v-5)/4$ blocks. The empty row has $b=(v-5)(v-16)/20$ blocks, by subtracting those four rows and $A$ from the $v(v-1)/20$ blocks in $D$. A match at $d$ from one block to another reverses to a match at $-d$ in the opposite direction. It therefore suffices to test $(N-1)/2$ shifts and all ordered block pairs within each row. [Trace partition](Erdos722FiveFacePartition.lean) · [Reversal](Erdos722HalfStepMatches.lean) · [Simultaneous avoidance](Erdos722HalfStepLabellings.lean)

For $v\ge21$ the fraction of bad labellings is bounded above by
$$
 F(v)=\frac{v-5}{2}\left(\frac{b^2}{\binom{v-9}{5}}+
                         \frac{4s^2}{\binom{v-8}{4}}\right).
$$
At $v=21$ this is $5648/6435$. For $v=21+w$, multiplying $1-F(v)$ by $20\prod_{i=8}^{13}(v-i)$ gives a polynomial in $w$ with coefficients $3022080,4362720,1608056,267765,22919,987,17$ in increasing order of degree. It is positive for every $w\ge0$, giving a good labelling at every admissible order beyond 5. [Exact row cost](Erdos722FiveFaceTraceBudget.lean) · [Polynomial calculation](Erdos722FiveFaceRationalBudget.lean) · [Finite budget](Erdos722FiveFaceFiniteBudget.lean)

## Sources and scope

DeepMind asks for an ordinary design at all sufficiently large admissible orders for each $1\le t<k$. Keevash proved the classical existence theorem. This result adds a simultaneous packing and a prescribed four-point face at $t=2,k=5$, with the full finite spectrum for this packing. The canonical general declaration still contains its original placeholder in the pinned source. [Pinned Erdős 722](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665)

Kramer and Magliveras found 197 disjoint $S(2,5,21)$ systems without requiring a common face. The bound of 17 here comes specifically from that face. Phelps studied cyclic large sets of triple systems with fixed points, and Teirlinck studied large sets with holes. The notebook's earlier fixed-face construction handles sufficiently large orders under $k\ge2t+2$. The endpoint $k=5$, $t=2$ requires the sharper labelling count. The live DeepMind, LTS, OMA and notebook searches found the approximate packing and the existing H2–H4 reductions. The inspected declarations did not give this universal five-block face spectrum. [Kramer and Magliveras](https://doi.org/10.1016/0097-3165(74)90026-0) · [Phelps](https://www.jstor.org/stable/2008449) · [Teirlinck](https://doi.org/10.1002/jcd.3180010108) · [Earlier notebook result](SharpCyclicFacePackings.md) · [Erdős–Hanani](https://github.com/google-deepmind/formal-conjectures/pull/4248) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/issues/17505) · [LTS catalogue](https://lefttosolve.com/api/solved)

Lean 4.33.1 independently rebuilt and kernel-replayed 96 modules with 129 internal import edges. All 17 new objects matched their strict builds byte-for-byte. The 31 new declarations and seven prerequisites used only standard axioms. Nine typed fixtures checked the host divisibility specialization, both boundary orders, the exact generator, binomial bound and smallest nontrivial budget. Only the pinned canonical general conjecture carried its existing placeholder axiom.

From the pinned Formal Conjectures Lake environment, run `lake env python3 "$runner" Erdos722ExactFiveFaceSpectrum`, with `runner` set to the notebook's `scripts/replay-research`.
