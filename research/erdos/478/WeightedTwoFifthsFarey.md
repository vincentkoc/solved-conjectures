# Factorial images on complete Farey windows of size almost $p^{2/5}$

Fix $0<\varepsilon<1/5$. For each prime $p$, put $Q=\lfloor p^{1/10-\varepsilon/2}\rfloor$, $H=\lfloor p^{1/5}\rfloor$, and take the actual integer set

$$
I_p=\bigcup_{\substack{2\le q\le Q,\ 1\le m<q\\(m,q)=1}}
[\lfloor mp/q\rfloor,\ \lfloor mp/q\rfloor+H]\cap\mathbb N.
$$

Outside a set of primes of ordinary relative density zero, all sufficiently large $p$ satisfy

$$
I_p\subseteq[1,p),\qquad |I_p|=(H+1)\sum_{q=2}^{Q}\varphi(q)
\ \ge\ p^{2/5-\varepsilon}/2304,
$$

$$
|I_p|-|\{i!\bmod p:i\in I_p\}|
\ \le\ |I_p|(3p^{-\varepsilon}+p^{-\varepsilon/2}).
$$

Through $X\ge2$ the exceptional primes number at most $(1+72/(1-\varepsilon))X^{1-\varepsilon}+1$. The lower bound on $|I_p|$ uses a family of reduced fractions with odd numerators and twice-odd denominators. The size identity counts **all** reduced fractions, and the separation inequality $Q^2(H+1)\le p$ makes their intervals disjoint. For $\varepsilon=1/50$ the input size is at least $p^{19/50}/2304$, with missing share at most $3p^{-1/50}+p^{-1/100}$. [Power law and exceptional count](Erdos478TwoFifthsFareyImages.lean) · [disjointness and quadratic Farey count](Erdos478WeightedFareyGeometry.lean)

## Rational coincidences and the prime score

More generally take $Q=\lfloor p^\alpha\rfloor$, $H=\lfloor p^\beta\rfloor$ with $\alpha,\beta\ge0$, $\gamma>0$ and $4\alpha+3\beta+2\gamma<1$. A prime is regular if $p^{2\gamma}W_p<1$, where $W_p$ sums $v_p(|\det|)/r^2$ over ordered quotient labels of nonzero determinant and maximum span $r$. The earlier valuation estimate gives ordinary relative density one for these primes. At each regular prime, every collection of $M$ rational anchors of denominator at most $Q$, valid span $h\le H$, and independently chosen nonzero multipliers has joint image size at least $M(h+1)-3M^2-Mh/p^\gamma$. For two windows of valid spans $h,k$ with distinct anchors or distinct multipliers, the intersection has size at most $3+\max(h,k)/p^\gamma$. The additive constant falls to two when a prime divides both denominators or either initial index is omitted, and to one when both initial indices are omitted and the denominators are coprime. The two-window theorem allows a zero second multiplier. [Joint bound](Erdos478WeightedAllDenominatorFamily.lean) · [two-window bounds](Erdos478WeightedMixedPairIntersections.lean) · [valuation budget](Erdos478WeightedAnchorBudget.lean)

Choose one representative per modular image value. Group omitted positions by their own anchor and their representative’s anchor. Within one such group, two matched positions have the same rational key when their left and right rising-factorial quotients agree over $\mathbb Q$. Reduced forward denominators give injectivity in the source offsets. The increasing and decreasing match bounds then limit a common-key class to three unaligned positions. If a group has size $n$, at least $(n-3)_+^2$ ordered pairs have different keys. Each such pair gives a nonzero determinant divisible by $p$. Its left ordered label recovers the original anchor and both offsets, so the pairs spend the shared prime score only once. Cauchy–Schwarz over all occupied anchor pairs yields the joint bound. [Rational keys](Erdos478WeightedMatchKeys.lean) · [coherent fibres](Erdos478CoherentKeyFibres.lean) · [energy inequality](Erdos478BoundedKeyEnergy.lean) · [determinant injection](Erdos478HeterogeneousDeterminantCharge.lean) · [cell multiplicity](Erdos478MixedCellMultiplicity.lean)

If $2\alpha<\beta$, the deficit on the complete Farey index set is at most $|I_p|(3p^{2\alpha-\beta}+p^{-\gamma})$. The preceding exact-quotient theorem needed $4\alpha+5\beta<1$, which fails for every member of the displayed $\varepsilon$ family. The preceding weighted family theorem required a common positive denominator valuation. [Complete weighted law](Erdos478CompleteWeightedFareyLaw.lean) · [exact-quotient notebook result](https://github.com/vincentkoc/solved-conjectures/pull/547) · [fixed-valuation weighted result](https://github.com/vincentkoc/solved-conjectures/pull/534)

## Finite check and relation to the conjecture

At $p=19813$, take $(\alpha,\beta,\gamma)=(1/7,1/9,1/50)$, which gives $Q=4$, $H=3$. Direct enumeration of all 193 quotient labels finds four ordered comparisons with nonzero determinant divisible by $p$. One compares $4/63$ and $315/8$, since $315\cdot63-4\cdot8=19813$. Reversal and reciprocal give the other three. Each has radius three and valuation one, hence $W_p=4/9$ and $p^{1/25}W_p<1$. This prime passes the weighted condition despite an actual determinant collision. The five unscaled windows have 20 indices and 20 distinct residues. The enumeration is a separate finite computation.

The pinned Erdős 478 statement asks for the limit $1-1/e$ of the image size on **all** indices in $[1,p)$ divided by $p$, along **all** primes. It remains open. Grebennikov, Sagdeev, Semchankau and Vasilevskii give a larger absolute lower bound of order $\sqrt p$ for the full factorial image. The result here controls the **share** of a prescribed union of shorter intervals. Bourgain, Garaev, Konyagin and Shparlinski study related short-interval multiplicative congruences. Live DeepMind and Open Math Agents searches and the Left to Solve target were checked. Historical priority is unestablished. [Pinned conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean) · [factorial residues](https://doi.org/10.4171/RMI/1422) · [short-interval congruences](https://arxiv.org/abs/1210.6429) · [Left to Solve](https://www.lefttosolve.com/p/Erdos478.erdos_478)

Ten modules compiled twice in strict Lean 4.33.1 with byte-identical objects. Independent exact-name kernel replay covered all 66 notebook modules in the import closure. Of the 28 public declarations, two are axiom-free and the rest use only `propext`, `Classical.choice` and `Quot.sound`. The host audit checked the exact conjecture signature and 18 interface or finite-parameter examples. From the pinned Lake environment, run the [notebook replay script](../../../scripts/replay-research) with `Erdos478TwoFifthsFareyImages` and `Erdos478WeightedMixedPairIntersections`.
