# Congruent legs of Pythagorean triples

For a positive period $m$, let $B(m)$ be the product of the full prime powers $p^{v_p(m)}$ in $m$ for which $p\not\equiv1,7\pmod8$. The set of gcds of positive Pythagorean legs with the same residue modulo $m$ consists of **all positive multiples of $B(m)$**. Every such gcd occurs with both legs above any prescribed bound. Thus $B(m)$ is the least gcd for the colouring by residues. Every colouring of period $m$ admits all these gcds, and merging colours can introduce additional ones. [Gcd spectrum and minimum](Green23LeastPeriodGcd.lean), [prime powers in the obstruction](Green23ObstructedPrimePart.lean)

After dividing both legs by their gcd $d$, congruence modulo $m$ becomes congruence modulo $q=m/\gcd(m,d)$. A prime divisor $p$ of $q$ cannot be two because primitive legs have opposite parity. For odd $p$, their common residue is a unit. The triple equation then makes $2$ a square modulo $p$. Conversely, for $q$ supported on primes $1,7\bmod8$, lift square roots of $2$ through each prime power and combine them by CRT. Choose arbitrarily large even $t$ with $(t-1)^2\equiv2\bmod q$. The primitive legs $t^2-1,2t$ agree modulo $q$. Scaling by $d$ recovers the required residue and gcd. Wegener treats the related question of a prescribed prime as the exact difference of two primitive legs. [Primitive obstruction](Green23PrimitiveCongruentLegs.lean), [lifting and CRT](Green23RootsOfTwoModuli.lean), [positive witnesses](Green23PositiveLegPairs.lean), [Wegener, Theorem 4.1](https://www.mathstat.dal.ca/FQ/Scanned/13-3/wegener.pdf)

## A fixed common residue

For odd $q>0$ and a unit $r$ modulo $q$, both legs of a primitive triple can lie in the specific class $r$ precisely when
\[
r=2(1+a)u^2,\qquad a^2=2,\qquad u\in(\mathbb Z/q\mathbb Z)^\times .
\]
Again both legs can be arbitrarily large. In Euclid's parametrization the even leg $2MN$ is a unit, so $N$ is invertible modulo $q$. Setting $a=M/N-1$ gives the formula. For the converse the parameter classes admit coprime lifts of opposite parity. [Fixed unit class theorem](Green23FixedLegResidue.lean), [coprime parameter lifts](Green23CoprimeParameterLifts.lean)

For a prime $p$ the number of common residue classes of primitive positive legs is
\[
\begin{cases}
p-1 & p\equiv7\pmod8,\\
(p-1)/2 & p\equiv1\pmod8,\\
0 & \text{otherwise}.
\end{cases}
\]
The class zero is impossible. For $p\equiv1\bmod8$, fix either square root $a$ of $2$. The qualifying classes have the same quadratic character as $2(1+a)$. The two root choices give coefficients whose product is $-4$, so they give opposite characters at $p\equiv7\bmod8$. [Character criterion](Green23PrimeLegClasses.lean), [prime residue counts](Green23PrimeResidueCount.lean)

## Testing a periodic colouring at any gcd

Take any predicate $P$ on ordered pairs of residues modulo $m$, and fix $d>0$. Test all parameter pairs $u,v\bmod 2m$ of opposite parity with no prime factor of $2m$ dividing both. Test $P$ on the two residues $d(u^2-v^2),2duv$ in each order. The test succeeds exactly when positive legs of gcd $d$ satisfy $P$, and exactly when both legs can exceed any bound. Necessity follows by reducing primitive Euclidean parameters. For sufficiency, fix a positive lift $N$ of $v$ and require the lift $M$ of $u$ to be one modulo each prime dividing $N$ outside $2m$. The two congruences are compatible. They permit arbitrarily large $M$ coprime to $N$. Taking $P(x,y)$ to mean equality of colours gives the exact test for arbitrary coarsenings of the residue colouring. [Finite parameter classes](Green23ResidueCharts.lean), [realization criterion](Green23PrimitiveChartCriterion.lean), [general gcd test](Green23PeriodicGcdTest.lean)

Frantzikinakis, Klurman and Moreira proved Green's existence theorem for arbitrary finite colourings. The results here describe gcds and leg residues under a periodicity hypothesis. The upstream predicate uses positive natural legs of equal colour with square sum of squares. The OMA reductions treat spectral recurrence and ratio recurrence for unrestricted colourings. [Frantzikinakis–Klurman–Moreira](https://arxiv.org/abs/2309.10636), [pinned Green 23](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/23.lean), [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1558), [spectral reduction](https://github.com/lefttosolve2/open-math-agents/pull/17867), [ratio reduction](https://github.com/lefttosolve2/open-math-agents/pull/51864)

## Verification

Lean 4.33.1 independently rebuilt and kernel-replayed all 13 modules. All 66 named axiom reports matched on development objects, independent objects and the original host comparison. Each used only axioms among `propext`, `Classical.choice` and `Quot.sound`. The comparison checked both positive legs in the pinned declaration, the unrestricted colouring type, the periodic specialization, the gcd and fixed-residue criteria, and the exact counts at 7 and 17. The source inventory covered 282 pinned upstream sources and 1,410 object components.

Enumeration checked 65,792 period/gcd combinations through period 256. For all 4,656 residue classes of periods up to 96, the finite parameter chart agreed with the root-class test. Exactly 403 classes occurred. For periods up to 32, enumeration of positive coprime parameter lifts reproduced all 2,368 ordered outputs of the finite charts across those periods.
