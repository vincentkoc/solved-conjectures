# Ordinary cyclic bases at orders twice a square

If \(m\ge3\) has at most two distinct prime divisors and \(D+D=\mathbb Z/(2m^2)\), then
\[
 |D|\ge 2m+1,\qquad |D|^2-2(2m^2)\ge4m+1.
\]
Equal summands are allowed. The theorem applies to every individual prime power and every product of powers of two distinct primes. At \(m=1,2\) the threshold fails: the whole group modulo 2 and \(\{0,1,3,4\}\) modulo 8 are bases of size \(2m\). The lower bound at larger roots leaves a relative error of order \(1/m\), compatible with Green 33. [Finite bound and small examples](Green33EvenSquareOrders.lean) · [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49)

There is a separate numerical test with arbitrarily many primes. For any \(m>1\), a basis of at most \(2m\) labels forces
\[
 1\le \frac{3}{m}+\sum_{\substack{p\mid m\\p\ {\rm prime}}}\sqrt{\frac{2}{p}}.
\]
Thus \(2m+1\) labels are necessary whenever the right side is below one. For example this applies for \(m>12\) when every prime divisor is at least \(4\omega(m)^2\), where \(\omega(m)\) counts distinct prime divisors. For every \(r\ge1\) there are arbitrarily large squarefree roots with precisely \(r\) prime divisors satisfying the bound. [Prime-divisor test](Green33TilingPrimeMass.lean) · [Squarefree families](Green33RoughSquareOrders.lean)

## The two layers at equality

Write \(D=2A\cup(1+2B)\) with \(A,B\subseteq G=\mathbb Z/m^2\). All odd residues must come from \(A+B\). Thus \(|A||B|\ge m^2\). If \(|D|\le2m\), equality forces \(|A|=|B|=m\) and addition \(A\times B\to G\) is bijective. Every even residue must lie in the other two sums, so \(G=(A+A)\cup(1+B+B)\). [Parity coordinates](Green33ParitySlideCoordinates.lean) · [Equality and carry](Green33TilingBalancedLayers.lean)

In a direct cyclic tiling, one tile has no difference which is a unit. This is the unit case of Sands's divisor exclusion. The proof here establishes the unit-dilation case of Tijdeman's theorem by Fourier inversion: a rational mask that vanishes at a character still vanishes at each coprime power of that character. Hence replacing \(A\) by \(uA\) preserves a direct tiling for every unit \(u\). Two unit differences, one in each tile, would give a collision after dilation by their ratio. If the modulus has just the prime divisors \(p,q\), two labels in the tile with no unit difference must agree modulo \(p\) or modulo \(q\). Two labels which differ in the first coordinate agree in the second, forcing that second coordinate for every label. A single prime is included by taking \(q=p\). This proper-subgroup consequence is classical. [Dilation](Green33TilingDilation.lean) · [Divisor exclusion](Green33TilingDivisorExclusion.lean) · [Łaba and Londner, Theorem 2.5](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/combinatorial-and-harmonicanalytic-methods-for-integer-tilings/21F92E36210451C3039EA5CC6D1883E8)

## Counting a missing fibre

Let \(\pi:G\to K\) be a surjection with \(A\) concentrated at one class. The direct tiling implies that every fibre of \(B\) under \(\pi\) has the same size \(d\). Each fibre of \(G\) has size \(|A|d=|B|d\). There are exactly \(|B|d\) ordered pairs \((b,b')\) whose sum projects to any prescribed \(z\). If \(B+B\) must cover the entire \(z\)-fibre, the restricted addition map is therefore bijective. Commutativity now forces \(b=b'\) for every pair in that fibre. [Exact fibre counts](Green33TilingFiberCensus.lean)

Since \(B\) projects onto \(K\), take any \(r\in K\) and choose entries in classes \(r,z-r\). They must coincide. It follows first that \(z=0\), then that \(2r=0\) for all \(r\), and finally that \(B\to K\) is injective as well as surjective. For a prime cyclic quotient, \(|B|=|K|=2\). In the parity-layer cover, a concentrated self-sum occupies one quotient class. Choose another class and remove the known carry from the other self-sum. It is a fibre of exactly the kind just counted, contradicting \(m>2\). Either tile may be the concentrated one. [Missing-fibre theorem](Green33TilingMissingFiber.lean)

## Many prime divisors

Let \(X\) be the layer with no unit difference. For every pair of distinct labels, some prime \(p\mid m\) places both labels in a common residue \(r\). For a fixed class of \(n_r\) labels there are at most \(n_r(n_r-1)/2\) distinct off-diagonal sums. All lie in a single sum class of ambient size \(m^2/p\). The smaller of these two bounds is at most \(n_r m/\sqrt{2p}\). Summing over the classes uses \(\sum_r n_r=m\), and the diagonals contribute at most \(m\) more labels in total. Consequently
\[
 |X+X|\le m+m^2\sum_{p\mid m}\frac1{\sqrt{2p}}.
\]
The opposite layer contributes at most \(m(m+1)/2\) sums. Their translates must cover \(m^2\) points, yielding the numerical test. The underlying sumset estimate also applies in general finite abelian groups when each pair agrees in one member of a finite family of quotients. [Two bounds for a single fibre](Green33TilingPairCaps.lean) · [Sumset under quotient agreement](Green33TilingQuotientAgreement.lean)

## Verification and scope

Direct enumeration through \(m=4\) tested normalized pairs with zero in each tile and every possible relative translate of the two self-sums. At \(m=3,4\) there were respectively 18 and 256 ordered direct tilings, and no translate covered the remaining layer. The small positive cases were also checked in Lean. The independent Lean 4.33.1 replay at **Green33RoughSquareOrders** checks 27 notebook modules. The ten new files contain 21 axiom reports. Codex assisted with the formalization. [Replay instructions](../README.md#replay)

Graham and Sloane and later Jia study extremal bases in finite cyclic groups. The original conjecture concerns arbitrarily large orders at vanishing relative error. This exact-budget result singles out an infinite family of moduli and does not supply a uniform relative gap. [Graham and Sloane](https://doi.org/10.1137/0601045) · [Extremal bases for finite cyclic groups](https://www.sciencedirect.com/science/article/pii/0022314X92900887) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613)
