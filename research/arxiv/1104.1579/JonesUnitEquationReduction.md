# Jones’s reducibility conjecture in 240 degrees and a finite test in every even degree

For $k\ge1$, Lenny Jones sets $t=2\lceil(k+1)/2\rceil+1$ and $m_t=2(2^t+1)/3$. His Conjecture 4.1 asks whether $P_{m_t,j}(X)=m_t+X+\cdots+X^j$ is reducible over $\mathbb Q$ exactly at $j=t$, for every $j\ge t-k$. The diagonal has the root $-2$. Every odd $t\ge3$ occurs at $k=t-2$, whose degree range starts at 2. Thus the remaining question is whether any odd $t\ge3$ and $j\ge2$, $j\ne t$, give a reducible polynomial. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Paper parameters and equivalence](CunninghamJonesPaperUnitReduction.lean)

**For 240 distinct degrees below 20,000, the polynomial is irreducible for every positive odd parameter.** A finite-field argument gives 202 degrees of the form $2q$, beginning $6,10,22,58,106,118$ and ending at $19{,}882$. A trace bound settles degree 26. A separate quartic test settles 37 degrees of the form $4q$, including degree 12. For every positive even degree, an explicit bound reduces the published question to finitely many parameters. A sharper test applies in certain twice-prime degrees. The general S-unit reduction below applies in arbitrary degrees with its stated hypotheses. The full conjecture remains open. [202 certified degrees](CunninghamJonesCertifiedAllParameterDegrees.lean) · [Degree 26](CunninghamJonesDegreeTwentySix.lean) · [Finite test](CunninghamJonesRungeConjecture.lean)

## A finite test in every positive even degree

Fix $q\ge1$ and put $n=2q$. For every natural constant $m>C_q$, the polynomial $P_{m,n}$ is irreducible over $\mathbb Q$. In Jones’s parameters, Conjecture 4.1 at degree $n$ is therefore equivalent to its instances with $t\le\lfloor\log_2(3C_q)\rfloor$. This equivalence retains the published conditions $k>0$, $t=2\lfloor(k+2)/2\rfloor+1$ and $t-k\le n$. It is unconditional in every positive even degree. The finite checks still depend on the degree. [Full theorem and paper equivalence](CunninghamJonesEvenTraceConjecture.lean)

Use the integer polynomials $A_q$ and scalars $D_q$ defined below. Write $E=A_q^2-D_q^2(X+\cdots+X^n)$, $L=\sum_i|[X^i]E|$ and $H=\sum_i 2^i|[X^i]A_q|$. Then
\[
 C_q=\max\left\{n(1+2n^2L^2)^q,\; \max(1,nH)^{\binom{n}{q}}\right\}.
\]
The polynomial $E$ has degree less than $q$. When $m>n(1+2n^2L^2)^q$, each root $z$ satisfies $n|2\operatorname{Re}A_q(z)|<1$. The sum of $A_q(z)$ over the roots of any monic integral factor, with multiplicity, is an integer by symmetry. Its absolute value is less than one, so it vanishes. [Root estimate](CunninghamJonesEvenTraceApproximation.lean) · [Integral factor trace](CunninghamJonesEvenTraceFactor.lean)

For $0<s<n$, form the product of the sums over every $s$-element subset of the numbered roots. This is an integer polynomial in $m$. It is nonzero because the generic group is $S_n$. If a generic subset sum vanished, transposing one root inside the subset with one outside would force the two $A_q$-values to agree. Symmetry would then make $A_q$ constant on all $n$ distinct roots, although $0<\deg A_q=q<n$. On $|m|=1$, every root has modulus at most two. The subset product has modulus at most $\max(1,nH)^{\binom{n}{q}}$ there. Parseval bounds its coefficients, and the integer root estimate bounds any natural $m$ at which it vanishes. [Subset product](CunninghamJonesEvenTraceResolvent.lean) · [Generic nonvanishing](CunninghamJonesEvenTraceGeneric.lean) · [Coefficient and root bounds](CunninghamJonesEvenTraceCircle.lean)

Peter Müller proved qualitative finiteness results for reducible integral specializations of general polynomials. In degree greater than five, an intransitive subgroup occurring infinitely often must fix a root. Here the even-degree polynomial has no rational root for positive integral $m$. The argument above supplies an explicit cutoff for positive $m$ in this family. The arithmetic check independently evaluated 32 additive-compound determinants in degrees 2, 4, 6 and 8 and compared them with 224 products over finite-field roots. The resulting bounds on $t$ are 8, 46, 234 and 1,126. [Müller (1999)](https://doi.org/10.1007/BF02775041) · [Monderer and Neftin, introduction](https://arxiv.org/pdf/2003.11324#page=1) · [Axiom and source comparison](CunninghamJonesEvenTraceComparison.lean)

## Uniform irreducibility

Let $q$ be an odd prime for which 2 has multiplicative order $q-1$ modulo $q$. If $q\bmod30$ belongs to $\{3,5,9,11,15,21,23,29\}$, then $P_{m_t,2q}$ is irreducible over $\mathbb Q$ for every odd $t$. Each of the 202 certificates verifies the primality, order and residue conditions independently of $t$. The theorem requires no assertion that 2 is primitive for infinitely many primes. The earlier sextic classification already covers degree 6 for every positive constant. [Order certificates](CunninghamJonesPrimitiveDegreeCount.lean) · [Earlier sextic classification](QuarticSexticShifts.md)

More generally, write $D=2^h$ with $h\ge0$. For $m\equiv2\bmod4$, reducibility of $P_{m,Dq}$ over $\mathbb Q$ is equivalent to having a monic integral divisor of degree exactly $D$. In characteristic two, the reduction contains $\Phi_q^D$, where $\Phi_q$ is irreducible of degree $q-1$. The earlier coprimality theorem for reductions of complementary factors puts that entire power on one side. The complementary factor has degree at most $D$, and the dyadic degree theorem makes its degree a multiple of $D$. [Factor-degree equivalence](CunninghamJonesCofactorDegreeTest.lean) · [Coprimality of the reductions](CunninghamJonesFiniteBinaryBlocks.lean) · [Dyadic degree divisibility](CunninghamJonesDyadicDegrees.lean)

At $D=2$ it suffices to exclude quadratic divisors. Here $m_t$ is either 1 or 2 modulo 5. Reduce the geometric sum modulo each monic $X^2-uX-v$ over $\mathbb F_5$. For $v\ne0$ the two remainder coefficients repeat after 120 steps. For $v=0$ the nonzero constant already excludes divisibility. Checking the residue classes over one period rules out every quadratic in the stated classes. Conversely, if $3\mid j+1$, any prescribed finite set of odd primes admits arbitrarily late odd $t$ for which $\Phi_3=X^2+X+1$ divides the reduction at **every** prime in the set. Indeed $m_t$ can be made 1 modulo their product. This identifies a limitation of that modular test for the remaining degrees. [Remainder calculation](CunninghamJonesQuadraticRemainderTest.lean) · [Periodic test](CunninghamJonesQuadraticResidueClasses.lean) · [Simultaneous obstruction](CunninghamJonesOddPrimeTestObstruction.lean)

## Degree 26

For every positive odd $t$, the degree-26 polynomial is irreducible over $\mathbb Q$. The prime part 13 has $\operatorname{ord}_{13}(2)=12$, so a rational factorization would yield a monic integral quadratic divisor. Since $3\mid27$, every fixed finite set of odd primes admits arbitrarily late parameters with a quadratic divisor in every reduction. An absolute height bound makes a finite-field exclusion possible in this degree. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Degree-26 theorem](CunninghamJonesDegreeTwentySix.lean)

Write $F(X)=X+\cdots+X^{26}$, $D=4^{13}$ and
$
A(X)=\sum_{i=0}^{13}4^{13-i}\binom{2i}{i}X^{13-i}.
$
Squaring gives $E=A^2-D^2F$ of degree 12 and coefficient absolute sum $38{,}452{,}197{,}089{,}912{,}896$. A root $z$ of a quadratic divisor $X^2-sX+b$ of $F+m$ is nonreal, with $s=z+\bar z$ and $b=|z|^2$. Its trace $T=A(z)+A(\bar z)$ is an integer. The identity $|w^2+c|^2=(|w|^2-c)^2+c(2\operatorname{Re}w)^2$, applied to $w=A(z)$ and $c=D^2m$, gives $D^2mT^2\le |E(z)|^2$. The relation $z^{27}=m-(m-1)z$ gives $|z|^{26}\le2m$. Hence $T=0$ whenever $b>656{,}617{,}631{,}840{,}774{,}946$. This calculation uses an explicit polynomial approximation in the spirit of Runge’s method for integral points. [Square certificate](CunninghamJonesSquareRootTwentysix.lean) · [Trace estimate](CunninghamJonesQuadraticRootTrace.lean) · [Walsh on Runge’s method](https://doi.org/10.4064/aa-62-2-157-172)

Reducing the quadratic relation modulo $b$ gives $X^2=sX$. Its two coefficient equations give $A(s)+A(0)=0$ when $T=0$, and $1+s+\cdots+s^{25}=0$, both modulo $b$. An explicit integer Bézout combination of these two univariate polynomials equals a positive 533-bit constant $C$, so $b\mid C$. The constant exceeds the trace threshold. This proves $m\le26C^{13}$ for **every** $m\ge2$ admitting a monic quadratic divisor at degree 26. For $m=m_t$ it gives $t\le6931$. [Bézout identity](CunninghamJonesTraceBezoutTwentysix.lean) · [Unconditional height bound](CunninghamJonesDegreeTwentySixBound.lean)

Twelve primes between 7 and 59 exclude all 3,466 remaining odd parameters. At each prime the proof enumerates the two coefficients of a possible monic quadratic divisor and checks the remainder. An independent integer calculation reproduced both the Bézout identity and the finite cover. Degree 26 lies outside the 202 degrees certified above. [Local residues](CunninghamJonesDegreeTwentySixResidues.lean) · [Finite cover](CunninghamJonesDegreeTwentySixParameterSieve.lean)


## Degree four times an odd prime

Suppose $q$ is an odd prime with $\operatorname{ord}_q(2)=q-1$. A rational factorization in degree $4q$ would give a monic integral quartic divisor. The degree-four test below excludes such a divisor for every positive odd Jones parameter in **37 distinct degrees below 20,000**, beginning $12,212,788$ and ending at $19{,}948$. All 37 degrees are divisible by four. Each of the preceding 203 degrees is twice an odd prime. [Degree certificate list](CunninghamJonesQuarticCertifiedCases.lean) · [Paper statement](CunninghamJonesQuarticOrbitCoverage.lean)

Modulo seven the constant $m_t$ belongs to $\{1,2,6\}$. Write a prospective quartic divisor as $X^4-dX^3-cX^2-bX-a$, where $a\ne0$. In the quotient by that quartic, let $(x,y,z,w)$ be the coefficients of the remainder of $X+\cdots+X^j$. Increasing $j$ by one sends them to $(aw,1+x+bw,y+cw,z+dw)$. Divisibility requires a scalar remainder equal to $-1$, $-2$ or $-6$. For degree twelve all 2,058 quartics exclude those remainders. [Remainder recurrence](CunninghamJonesQuarticHornerSieve.lean) · [Degree twelve](CunninghamJonesQuarticResidueFamilies.lean)

One period works at every degree. Each irreducible component of $(X-1)A$, where $A$ is a quartic with nonzero constant, has degree $e\le4$ and divides $X^{7^e-1}-1$. The four integers $7^e-1$ divide $136{,}800$. Taking the seventh power in characteristic seven accounts for multiplicities up to five. Thus $(X-1)A\mid X^{957600}-1$, and the geometric-sum remainder depends only on $j\bmod957600$. [Period proof](CunninghamJonesQuarticDegreeProgressions.lean)

The return times of the 2,058 quartic recurrences give 379 congruences covering every hit of the three scalar states. Avoiding all those congruences at $j=4q$ therefore proves the paper's assertion at that degree. The criterion depends only on $q\bmod239400$. An independent integer enumeration accepted 28,978 of the 119,700 odd residue classes. The primality and multiplicative-order hypotheses on $q$ still govern the irreducibility conclusion. The 37 listed prime parts satisfy both hypotheses. A separate calculation used binary exponentiation modulo $(X-1)A$ to test the trinomial $X^{j+1}+(m-1)X-m$ in 290,178 combinations. It recovered the exclusions and found quartic divisors in each of ten control degrees. [Orbit certificates](CunninghamJonesQuarticOrbitCertificates.lean) · [Kernel comparison](CunninghamJonesDegreeTwelveComparison.lean)

## A finite test in degree twice a prime

Fix an odd prime $q$ with $\operatorname{ord}_q(2)=q-1$. Jones's conjecture 4.1 in degree $2q$ reduces **unconditionally** to its instances with
\[
t\le \left\lfloor\log_2(3M_q)\right\rfloor.
\]
The statement retains the paper's $k>0$, $t=2\lfloor (k+2)/2\rfloor+1$ and $t-k\le 2q$. For every odd $t$ above the cutoff, $P_{m_t,2q}$ is irreducible over $\mathbb Q$. The finite interval still needs verification in each degree. This reduction uses the earlier exact quadratic-divisor criterion and replaces the effective unit-equation input in these degrees. [Jones, conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Finite parameter theorem](CunninghamJonesRungeConjecture.lean)

Here is the integer $M_q$ used in the theorem. Put $D_0=O_0=A_0=1$, and recursively set
\[
D_{i+1}=2(i+1)D_i,\qquad O_{i+1}=(2i+1)O_i,\qquad
A_{i+1}(X)=O_{i+1}+2(i+1)XA_i(X).
\]
Write $F=X+\cdots+X^{2q}$, $E=A_q^2-D_q^2F$, $L=\sum_j|[X^j]E|$, $G=1+\cdots+X^{2q-1}$ and $H=(A_q+O_q)/2$. Set
\[
 B_q=\max\{2L^2,\,2|\operatorname{Res}(G,H)|\},\qquad M_q=2q B_q^q.
\]
For **every** $q\ge2$ and integer constant $m\ge2$, a monic integral quadratic divisor of $P_{m,2q}$ forces $m\le M_q$. No primality or multiplicative-order assumption on $q$ enters the bound on quadratic divisors. The order hypothesis identifies all possible rational factorizations for Jones's parameters in the previous paragraph. [Coefficient recurrence](CunninghamJonesRungePolynomials.lean) · [Quadratic divisor bound](CunninghamJonesRungeBound.lean)

The differential identity $2X(X-1)A'_q-(2qX-2q-1)A_q=(2q+1)O_q$ shows that $(X-1)A_q^2-D_q^2X^{2q+1}$ has degree at most $q$. It follows that $E$ has degree below $q$. At a nonreal quadratic root $z$, with trace $s$ and norm $b$, the trace estimate used in degree 26 now gives $A_q(z)+A_q(\bar z)=0$ when $b>2L^2$. Reduction modulo $b$ gives $G(s)=2H(s)=0$. The integral resultant identity gives $b\mid 2\operatorname{Res}(G,H)$, including even $b$. [Error degree](CunninghamJonesRungeErrorDegree.lean) · [Trace estimate](CunninghamJonesRungeTraceSize.lean) · [Integral divisibility](CunninghamJonesRungeDivisibility.lean)

To see that the resultant is nonzero, write $G=(X+1)W$ with $W=1+X^2+\cdots+X^{2q-2}$. The recurrence at $-1$ gives $H(-1)\ne0$ for $q\ge2$. Modulo 2, $H=1+qX$. For even $q$ this is 1. For odd $q$, $W(1)=1\bmod 2$. Thus $\operatorname{Res}(W,H)$ is odd, and $\operatorname{Res}(G,H)=H(-1)\operatorname{Res}(W,H)\ne0$. Finally $|z|^{2q}=b^q$ and $|F(z)|=m\le 2q b^q$ give the bound. [Trace at minus one](CunninghamJonesRungeTraceHalves.lean) · [Nonvanishing resultant](CunninghamJonesRungeCoprime.lean)

Independent integer arithmetic recomputed the polynomial coefficients, cancellation and both resultants by fraction-free elimination for $1\le q\le24$. At $q=1$ the resultant vanishes. The general formula gives parameter cutoffs 77, 491 and 14,462 in degrees 6, 10 and 26 respectively. The sharper degree-26 certificate above checks every remaining odd parameter.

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
| Degree 26 at every odd parameter | 56 | 119 | 229 | 43 |
| Unconditional twice-prime cutoff | 61 | 137 | 254 | 35 |
| Every positive even degree | 42 | 121 | 184 | 2 |
| Quartic reduction and 37 degree certificates | 63 | 418 | 536 | 50 |

Separate joined audits checked declaration ownership and axioms across the original 306 declarations in 40 proof modules and 759 declarations in the 46 subsequent proof modules. All dependencies reported were among `propext`, `Classical.choice` and `Quot.sound`. The declaration counting the 202 distinct degrees is axiom-free.

An independent arithmetic check recovered the same 202 qualifying prime parts below 10,000. Integer division tested 102,050 candidate factor, degree and parameter combinations for the unit reduction. Separate tests covered 800 cutoff inequalities and 3,910 root estimates. [Unit comparison](CunninghamJonesUnitReductionComparison.lean) · [Cutoff comparison](CunninghamJonesEffectiveCutoffComparison.lean) · [Degree comparison](CunninghamJonesFixedDegreeConjectureComparison.lean)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesUnitReductionComparison CunninghamJonesEffectiveCutoffComparison CunninghamJonesFixedDegreeConjectureComparison CunninghamJonesDegreeTwentySixComparison CunninghamJonesRungeConjectureComparison CunninghamJonesEvenTraceComparison CunninghamJonesDegreeTwelveComparison)
~~~

Codex assisted with the formalization.
