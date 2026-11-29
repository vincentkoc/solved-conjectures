# Ordinary bases at every sufficiently large order twice a square

For all sufficiently large integers \(m\), an ordinary full two-basis \(D\) of \(\mathbb Z/(2m^2)\) satisfies
\[
 |D|\ge 2m+1,\qquad |D|^2-2|\mathbb Z/(2m^2)|\ge4m+1.
\]
If \(D\) is invariant under \(x\mapsto c-x\) for some \(c\), both bounds hold at every \(m\ge3\). The two small roots admit bases of size \(2m\). Equal summands are allowed throughout. The modulus restriction and the additive size gap leave the limiting \(\sqrt2\) question open. [Theorems](Green33AllEvenSquareOrders.lean) · [Small roots and prime-divisor cases](EVEN-SQUARE-ORDERS.md) · [Pinned Green 33 statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49)

## Difference counts for the parity layers

At size at most \(2m\), the even and odd labels give sets \(A,B\subset G=\mathbb Z/m^2\) of size \(m\) each. Every element of \(G\) has a unique representation \(a+b\) with \(a\in A,b\in B\), and the even residues of the original cover require \((A+A)\cup(1+B+B)=G\). A reflection interchanging the layers would give two distinct mixed representations of the reflection center. A layer-preserving reflection gives centers \(s\) and \(s-1\) for \(A,B\), respectively. Hence \(E=A-A\) and \(F=B-B\) cover \(G\). Uniqueness of mixed sums gives \(E\cap F=\{0\}\). Sands' divisor exclusion for cyclic tilings implies that one of \(E,F\) contains no unit of \(\mathbb Z/m^2\). Relabel so that this is \(E\). [Layer reflection](Green33SquareLayerReflection.lean) · [Divisor exclusion](Green33TilingDivisorExclusion.lean) · [Łaba and Londner, Theorem 2.5](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/combinatorial-and-harmonicanalytic-methods-for-integer-tilings/21F92E36210451C3039EA5CC6D1883E8)

For \(T\subset E\), reflect and exchange a pair representing a difference in \(T\). This gives a second pair unless \(a+b=s\), with at most \(m\) exceptions over all of \(T\). Thus \(2|T|\) is at most the number of ordered difference pairs in \(T\) plus \(m\). Off zero those pairs are off-diagonal, giving \(2|E|\le m^2+2\). The same bound for \(F\), together with the common zero and full union, gives \(m^2\le 2|E|\). [Difference counts](Green33ReflectedDifferenceTargets.lean)

For any surjection \(G\to K\) with kernel \(J\), at least \(m^2/|K|=|J|\) ordered pairs in \(A^2\) agree modulo \(J\), by Cauchy–Schwarz on the class sizes. Apply the difference bound to \(E\setminus J\) and use the global lower bound on \(2|E|\). This gives \(2|E\cap J|\ge |J|-m\). The corresponding estimate for \(F\) and the single common zero give \(2|E\cap J|\le |J|+m+2\). [Quotient kernel bound](Green33TilingKernelDiscrepancy.lean)

## Counting the missing units

Write \(r=\omega(m)\). A residue is a unit exactly when it avoids the zero classes of every prime divisor. Inclusion–exclusion applied to \(2\mathbf 1_E-1\) on these classes counts the missing units with error at most \(m+2\) for each nonempty intersection, and at most \(2\) on the whole group. Consequently
\[
 m\varphi(m)\le(2^r-1)(m+2)+2.
\]
For \(r\ge3\), the prime factors give \(\varphi(m)\ge 2^r\) and \(m>2^{r+1}\), contradicting this inequality. The earlier obstruction for at most two prime divisors handles the remaining reflected cases. Finally the notebook's uniform reflection theorem at squared deficit zero supplies the symmetry at all sufficiently large roots. [Unit sieve](Green33TilingUnitSieve.lean) · [Prime product bounds](Green33TilingThreePrimeSize.lean) · [Uniform reflection theorem](Green33AbelianBoundedDefect.lean)

## Odd-degree diameter-two circulants

For \(m\ge3\), a cyclic Cayley graph of diameter at most two and degree at most \(2m-1\) has at most \(2m^2-2\) vertices. Adjoin zero to its symmetric connection set. The resulting basis is reflected about zero, so the preceding finite theorem excludes order \(2m^2\). At odd order the nonzero generators occur in distinct inverse pairs. The unused degree unit then excludes order \(2m^2-1\). The result also bounds the notebook maximum at exact degree and exact diameter. Degree three attains order eight. At degree five the upper bound sixteen is sharp, as witnessed by \(\{\pm1,\pm3,8\}\) in \(\mathbb Z/16\). [Circulant theorem and examples](Green33OddCirculantMooreBound.lean) · [Extremal order definition](Green33UndirectedOrders.lean)

The classical odd-degree abelian bound of Boesch and Wang is \(2m^2\) at diameter two, and the exact degree-five case is due to Dougherty and Faber. Leung and Zhou's Corollary 1.3 treats even degrees at least six in abelian Cayley graphs. Our formal argument here applies to odd degrees in cyclic groups. [Lewis, §2.2 and §2.3](https://oro.open.ac.uk/79378/1/Thesis%20Robert%20R%20Lewis.pdf) · [Leung and Zhou, Corollary 1.3](https://arxiv.org/pdf/1808.08520#page=4)

## Verification

Enumeration checked both sides of 9,818 quotient cuts for 2,486 normalized reflected sets of size at most six in orders at most sixteen, and the prime-factor contradiction for every applicable root through 10,000. The public statements were also compared directly with the pinned ordinary sumset predicate and with the vertex-to-vertex two-step formulation. The independent Lean 4.33.1 replay starts at **Green33OddCirculantMooreBound**. Codex assisted with the formalization. [Replay instructions](../README.md#replay) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613)
