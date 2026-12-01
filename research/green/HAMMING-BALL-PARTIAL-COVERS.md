# Partial covers of binary Hamming balls

Let $B_r(n)$ consist of the words of weight at most $r$ in $\mathbb F_2^n$. For any $d\le n$ and translate budget $m$, the maximum number of ball points in $T+W$ over all subspaces of dimension at most $d$ and all $|T|\le m$ is
\[
\sum_{i=0}^{\min(d,r)} \binom di
      \min\left(m,\sum_{j=0}^{r-i}\binom{n-d}{j}\right).
\]
A coordinate $d$-space and a choice of at most $m$ translates attain this maximum at **every radius simultaneously**. This includes zero dimensions, radii and budgets. For the subgroup-size cap $|W|\le |B_r(n)|$ in Green 49, take $d=\lfloor\log_2|B_r(n)|\rfloor$. [Exact profile and attainment](Green49PartialCosetMaximum.lean), [literal size budget](Green49LiteralBallBudget.lean), [pinned Green 49](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/49.lean).

## Fixed positive fractions

Write $H(p)=-p\log p-(1-p)\log(1-p)$ in nats. For any sequence $r_n/n\to p\in(0,1/2)$ and fixed $0<\eta<1$, let $M_n(\eta)$ be the least number of translates of one admissible subspace covering at least $\eta |B_{r_n}(n)|$ points. Then
\[
\frac{\log M_n(\eta)}n\longrightarrow
    \left(1-\frac{H(p)}{\log 2}\right)H(p).
\]
For any eventually positive budgets $m_n$ with $\log m_n/n\to t$, the maximum covered fraction tends to zero if $t$ is below this number, and to one if $t$ is above it. With externally prescribed rank budgets $d_n\le n$ satisfying $(n-d_n)/n\to\beta>0$, the corresponding fixed-fraction exponent is $\beta H(p)$. The conclusions cover arbitrary subspaces, including ones chosen separately for each dimension and budget. [Least-budget equivalence and zero-one law](Green49BallCoverThreshold.lean), [general rank budget](Green49PartialCoverConfidence.lean).

For $p<1/4$ the actual doubling constant $K_n=|B_{r_n}(n)+B_{r_n}(n)|/|B_{r_n}(n)|$ has $\log K_n/n\to H(2p)-H(p)$. Consequently, if a single bound $C K^c$ works for all finite nonempty binary sets with doubling at most $K$, subgroup size at most the input size, and a fixed positive covered proportion, then **$c>1.22668$**, for every fixed leading constant $C>0$. The certificate uses $p=1/144$ and bounds the relevant logarithms by rational Taylor estimates. The theorem allows $0<\eta\le1$ for this necessary bound. The fixed-fraction limit above takes $\eta<1$. Green and Tao's full-coverage Hamming-ball example already forces $c\ge1.46601\ldots$ by optimizing a different rate. [Exponent obstruction](Green49RobustPfrExponent.lean), [rational certificate](Green49DyadicLogCertificate.lean), [Green–Tao, Lemma 2.15 and §4](https://arxiv.org/pdf/math/0703668).

## Proof

A minimal separating coordinate set $J$ for $W$ projects bijectively onto $d$ bits. For a fixed assignment of weight $i$ on $J$, each coset supplies at most one outside word. The available words form the outside ball of radius $r-i$. Thus each section contributes at most the smaller of the number of translates and the number available. With $W$ supported on $J$, the lightest outside words saturate every section because these outside balls are nested. Enlarging the coordinate space covers the dimension-at-most case. [Information coordinates](Green49CosetInformationSets.lean), [fibre bound](Green49PartialCosetSlices.lean), [common attaining labels](Green49CoordinateCosetRealization.lean).

To pass to the rate, first take a budget consisting of every outside word through weight $s$. The exact optimizer covers the points whose outside weight is at most $s$. Tilting the total weight at $z=r/(n-r)$ makes the radius-$r$ binomial shell a mode. For the uniform ball, tests of the outside weight $Y$ obey the upper moment bound $(n+1)(1-r/n+(r/n)v)^{n-d}$ for $\mathbb E[v^Y]$ at positive $v$ (the proof uses its pointwise tail form). At a limiting outside density $q\ne p$, the choice $v=q(1-p)/(p(1-q))$ has strictly negative log tail exponent. The cost of a complete outside shell at density $q<1/2$ is $\beta H(q)$ per ambient coordinate. Taking $q$ from either side of $p$ gives the threshold. [Outside-shell identity](Green49OutsideShellProfile.lean), [pointwise tail test](Green49ConditionalShellTails.lean), [strict decay](Green49TiltedShellDecay.lean), [rounded budgets](Green49RoundedShellBudgets.lean).

## Sources and verification

Gowers, Green, Manners and Tao proved the unrestricted polynomial Freiman–Ruzsa covering theorem. The existing Lean PFR project and OMA's pinned port address that statement. Green and Tao's earlier Hamming-ball proof supplies the full-projection idea and the full-cover comparison. The notebook's signed identity $B_r+B_r=B_{2r}$ supplies the actual doubling constant here. The pinned Green declaration quantifies a natural exponent. The comparison checks its original leading factor two and literal set inclusion via the proportion-one predicate and the real-power identity at natural exponents. The quantitative obstruction quantifies a real exponent. [Gowers–Green–Manners–Tao](https://doi.org/10.4007/annals.2025.201.2.5), [Lean PFR](https://github.com/teorth/pfr/tree/7d6404b79b11), [OMA port](https://github.com/lefttosolve2/open-math-agents/pull/6174), [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1605), [ball doubling](Green51HammingBallCosets.lean).

Lean 4.33.1 independently rebuilt and kernel-replayed all 40 notebook modules, including 22 new modules and 18 signed predecessors. The development, clean replay and host-comparison axiom reports agreed for 103 new and 108 predecessor declarations, using only standard axioms. The host inventory contained 283 original sources and 1,415 object components. Exact enumeration checked 3,290 subspaces in dimensions zero through six, 22,438 subspace/radius pairs, and 223,632 translate budgets. At density $1/100$ a separate integer count compared the minimum translate costs at 10%, 50% and 90% coverage in dimensions up to 20,000. Replay log SHA-256 is `37a7ca0c2b669c27ae26c14c1647392c3efd604a5a23da438e57295b173a8796`.

From the pinned Formal Conjectures Lake environment, run the notebook replay script on `Green49RobustPfrExponent`.
