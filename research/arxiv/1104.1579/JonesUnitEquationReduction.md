# Jones’s reducibility conjecture in 202 degrees and bounds for the remaining tests

For $k\ge1$, Lenny Jones sets $t=2\lceil(k+1)/2\rceil+1$ and $m_t=2(2^t+1)/3$. His Conjecture 4.1 asks whether $P_{m_t,j}(X)=m_t+X+\cdots+X^j$ is reducible over $\mathbb Q$ exactly at $j=t$, for every $j\ge t-k$. The diagonal has the root $-2$. Every odd $t\ge3$ occurs at $k=t-2$, whose degree range starts at 2. Thus the remaining question is whether any odd $t\ge3$ and $j\ge2$, $j\ne t$, give a reducible polynomial. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Paper parameters and equivalence](CunninghamJonesPaperUnitReduction.lean)

**For 202 distinct degrees below 20,000, the polynomial is irreducible for every positive odd parameter.** The list begins $6,10,22,58,106,118$ and ends at $19{,}882$. The uniform theorem below also applies beyond that list. For arbitrary degrees the note gives an unconditional equivalence to unit-equation tests, a conditional bound on the number of exceptions, and a separate conditional bound on their largest parameter. The full conjecture remains open. [Certified degrees](CunninghamJonesCertifiedAllParameterDegrees.lean) · [Uniform theorem](CunninghamJonesAllParameterDegreeSlices.lean)

## Uniform irreducibility

Let $q$ be an odd prime for which 2 has multiplicative order $q-1$ modulo $q$. If $q\bmod30$ belongs to $\{3,5,9,11,15,21,23,29\}$, then $P_{m_t,2q}$ is irreducible over $\mathbb Q$ for every odd $t$. Each of the 202 certificates verifies the primality, order and residue conditions independently of $t$. The theorem requires no assertion that 2 is primitive for infinitely many primes. The earlier sextic classification already covers degree 6 for every positive constant. [Order certificates](CunninghamJonesPrimitiveDegreeCount.lean) · [Earlier sextic classification](QuarticSexticShifts.md)

More generally, write $D=2^h$ with $h\ge0$. For $m\equiv2\bmod4$, reducibility of $P_{m,Dq}$ over $\mathbb Q$ is equivalent to having a monic integral divisor of degree exactly $D$. In characteristic two, the reduction contains $\Phi_q^D$, where $\Phi_q$ is irreducible of degree $q-1$. The earlier coprimality theorem for reductions of complementary factors puts that entire power on one side. The complementary factor has degree at most $D$, and the dyadic degree theorem makes its degree a multiple of $D$. [Factor-degree equivalence](CunninghamJonesCofactorDegreeTest.lean) · [Coprimality of the reductions](CunninghamJonesFiniteBinaryBlocks.lean) · [Dyadic degree divisibility](CunninghamJonesDyadicDegrees.lean)

At $D=2$ it suffices to exclude quadratic divisors. Here $m_t$ is either 1 or 2 modulo 5. Reduce the geometric sum modulo each monic $X^2-uX-v$ over $\mathbb F_5$. For $v\ne0$ the two remainder coefficients repeat after 120 steps. For $v=0$ the nonzero constant already excludes divisibility. Checking the residue classes over one period rules out every quadratic in the stated classes. Conversely, if $3\mid j+1$, any prescribed finite set of odd primes admits arbitrarily late odd $t$ for which $\Phi_3=X^2+X+1$ divides the reduction at **every** prime in the set. Indeed $m_t$ can be made 1 modulo their product. This identifies a limitation of that modular test for the remaining degrees. [Remainder calculation](CunninghamJonesQuadraticRemainderTest.lean) · [Periodic test](CunninghamJonesQuadraticResidueClasses.lean) · [Simultaneous obstruction](CunninghamJonesOddPrimeTestObstruction.lean)

## Detecting an exception by an S-unit equation

For $j\ge2$, let $K_j$ be the splitting field of $G_j$, where $G_0=1$ and $G_{i+1}=XG_i+3\cdot2^i$. The $j$ nodes $x_i=2/\gamma_i$, for roots $\gamma_i$ of $G_j$, are distinct and satisfy $3P_{0,j}(x_i)=-2$. The Eisenstein criterion at 3 gives each node degree $j$. Suppose $P_{m_t,j}=AB$ with $A$ monic integral of degree $1\le d\le j/2$. Then $3A(x_i)B(x_i)=2^{t+1}$. Each $A(x_i)$ is an ordinary S-unit, where $S$ contains the archimedean places and the finite places over 2 and 3. [Nodes](CunninghamJonesEisensteinUnitFibre.lean) · [Injective evaluation](CunninghamJonesUnitFibreRecovery.lean) · [S-units](CunninghamJonesUnitFinitePlaces.lean)

Interpolate the leading coefficient of $A$ on $d+1$ nodes. Removing vanishing subsums from the resulting equation $\sum c_i A(x_i)=1$ gives a nondegenerate S-unit solution on a nonempty support. One coordinate determines $A$, because its degree is smaller than that of the node. The remainder of $P_{0,j}$ modulo $A$ must equal $-m_t$. Its constant coefficient supplies a candidate $t$, and polynomial division checks the candidate against the exact Jones constant. The paper's conjecture holds if and only if these tests recover no off-diagonal exception at any $j\ge2$. [Unit equations](CunninghamJonesOrdinaryUnitEquation.lean) · [Decoder](CunninghamJonesUnitParameterDecoder.lean) · [Both implications](CunninghamJonesPaperUnitReduction.lean)

With the explicit input `EvertseInput`, the number of distinct exceptional parameters at a fixed $j$ is at most $j\,2^j(2^{35}j^2)^{3j^3j!}$. Evertse's Theorem 3 supplies the mathematical input on nondegenerate equations. Here the support length is at most $j$ and $|S|\le3[K_j:\mathbb Q]\le3j!$. [Evertse, Theorem 3](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0122/LOG_0037.pdf#page=7) · [Counting theorem](CunninghamJonesFixedDegreeUnitBound.lean)

## A finite range at each degree

For an embedding $\sigma:K_j\to\mathbb C$, let $e_\sigma$ be 1 at a real place and 2 at a complex place. Write $h(u)$ for absolute logarithmic height. The input `GyoryInput` assumes that every S-unit $u\ne1$ of positive height satisfies
$$
e_\sigma\log|\sigma(u)-1|\ \ge\ -N_j\max(1,\log(2h(u))).
$$
A natural upper bound on the constant from Győry's corrected Proposition 5 suffices, with $\alpha=1$, $H=1$ and $N(v)=2$ there. Lean checks the height and place normalizations and treats zero height separately. A numerical $N_j$ and a formal proof of that proposition remain external inputs. [Győry, Proposition 5](https://publi.math.unideb.hu/paper/2308/download/10_5486_PMD_2019_8557.pdf#page=11) · [Published correction](https://doi.org/10.5486/PMD.2020.9043) · [Normalization](CunninghamJonesGyoryNormalization.lean)

Set $f=j!$, $D=2+4[fj+j(f(2j+3)+3jf)]$, $C=2(N_j+f)$ and $H=4\cdot2^j(2jD)^C$. Given the stated input at each $j\ge2$, the full conjecture is equivalent to checking only the odd $3\le t<T_j$ with $t\ne j$ at that degree, where
$$
T_j=2j\left[2+(C+1)\left(H(C+1)^C+1\right)\right].
$$
The unequal node values of a proper factor give an S-unit quotient whose distance from 1 decays exponentially in $t$. Its height grows at most linearly in $t$. The lower bound for the distance forces the cutoff. Degrees $j$ remain unbounded. [Height bound](CunninghamJonesUnitHeightScale.lean) · [Exponential cutoff](CunninghamJonesExponentialCutoff.lean) · [Paper equivalence](CunninghamJonesBoundedPaperCriterion.lean)

## Verification

DeepMind's pinned file states the two infinitude questions for *integer* Cunningham chains of each positive exact length. The comparison files unfold both recurrence predicates and compare the type of each open declaration. The results above concern Jones's polynomial conjecture. The live canonical file matched the pinned blob. Checks of the DeepMind issue and PRs, Left to Solve, Open Math Agents and the personal notebook identified the integer-chain formalizations and the earlier polynomial work cited above. [Pinned file](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

Independent builds in Lean 4.33.1 checked all 282 recursively resolved Formal Conjectures sources against the pin and verified 1,410 compiler object parts. Each clean closure was kernel-replayed one module at a time.

| Comparison | Replayed modules | Named declarations audited | Printed axiom reports | Axiom-free reports |
| --- | ---: | ---: | ---: | ---: |
| S-unit reconstruction | 19 | 154 | 182 | 6 |
| Effective parameter cutoff | 32 | 80 | 123 | 5 |
| Uniform degree cases | 51 | 104 | 211 | 36 |

A joined audit checked declaration ownership and axioms across all 306 declarations in the 40 proof modules. All dependencies reported were among `propext`, `Classical.choice` and `Quot.sound`. The declaration counting the 202 distinct degrees is axiom-free.

An independent arithmetic check recovered the same 202 qualifying prime parts below 10,000. Integer division tested 102,050 candidate factor, degree and parameter combinations for the unit reduction. Separate tests covered 800 cutoff inequalities and 3,910 root estimates. [Unit comparison](CunninghamJonesUnitReductionComparison.lean) · [Cutoff comparison](CunninghamJonesEffectiveCutoffComparison.lean) · [Degree comparison](CunninghamJonesFixedDegreeConjectureComparison.lean)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesUnitReductionComparison CunninghamJonesEffectiveCutoffComparison CunninghamJonesFixedDegreeConjectureComparison)
~~~

Codex assisted with the formalization.
