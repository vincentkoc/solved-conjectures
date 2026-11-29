# Simultaneous shifted Hosoya gcds at prime inputs

Let $U_n=F_n+L_{n+1}=2F_n+F_{n+2}$. For a finite set $F$ of quadruples $(c,r,d,k)$ with $c,r\ge0$ and $d,k>0$, ask for primes $p$ satisfying **all** the equations
$$
\gcd(p+c,U_{r+d(p+c)})=k,\qquad (c,r,d,k)\in F.
$$
The ordinary count of these primes through $x$, divided by $\pi(x)$, converges. Its limit is positive exactly when one reduced residue satisfies the finite test below. The same condition is equivalent to infinitely many simultaneous prime witnesses. Conditions involving the same value or the same shift are allowed. [Unconditional theorems](HosoyaOrdinaryJointPrimeSupport.lean.in) · [Single-test theorem](ShiftedPrimeGcdSupport.md)

## The common modulus

Put $C=\{0\}\cup\{c:(c,r,d,k)\in F\}$. Choose $A>0$ such that $A\mid F_A$, $k^2\mid A$ for every target, and every prime $q\le |C|$ divides $A$. For each unit $a$ modulo $A$, test
$$
\gcd(A,a+c,U_{r+d(a+c)})=k
$$
for every quadruple. A unit must pass all tests **at the same residue**. One universal choice is $(2(H+2))!$, where $H$ is the maximum of $|C|$ and the squared targets. If all units fail, every genuine prime witness divides $A$. A single witness coprime to $A$ therefore suffices to certify positive density. [Local test and exceptions](HosoyaJointPrimeLocal.lean) · [Equivalence and uniform lower bound](HosoyaJointPrimeSupport.lean)

For fixed $A$, $|C|$ and $W=\sum_{(c,r,d,k)\in F}(d+1)$, one positive lower bound applies to every admitted family. No numerical value of that bound is needed for the finite test. Existence of the density follows by approximating the exact simultaneous event with finite periodic tests and bounding the total error by the sum of the separate clipping errors. To prove positivity, start in a passing class and require all the translates $p+c$, including $p$ itself, to be units at the remaining sieving primes. At each $q>|C|$ there are at least $q-|C|$ choices. The CRT gives a retained main term of order at least $1/(A(\log Y)^{|C|^2})$. With $Y=K^2$, the total large-prime loss is at most $W$ times the existing rank tail, of order $(1+\log K)/K$. [Frequency limit](HosoyaJointGcdFrequencyLimit.lean) · [Local unit counts](HosoyaJointUnitSieve.lean) · [Euler bound](HosoyaJointUnitMass.lean) · [Simultaneous residue count](HosoyaJointPrimeResidues.lean) · [Tail estimate](HosoyaJointPrimeEstimate.lean) · [Comparison of rates](HosoyaJointPrimeScale.lean)

## Disjoint positive marginals

Consider $U_{9+2p}$. Each condition $\gcd(p+1,U_{9+2p})=1$ and $\gcd(p+2,U_{9+2p})=1$ holds on a positive proportion of primes. For $A=12$ the passing unit sets are respectively $\{1,7\}$ and $\{5,11\}$. Their intersection is empty. Exactly one prime, $p=3$, satisfies both equations. At this input $U_{15}=2817=3\cdot939$. In fact $U_{9+2p}$ is composite at every prime input. This example distinguishes individual support from joint support. [Marginals, unique witness and composite values](HosoyaJointPrimePair.lean)

More generally, fix $b\ge0$ and $d>0$, and use any finite set of translates $c$ satisfying $dc\le b$. Take offset $b-dc$ and target one in each test. If $U_{b+dp}$ is prime, each $p+c$ is positive and smaller than that term, so every gcd is one. An empty local intersection therefore confines prime inputs giving a prime value to the divisors of $A$. Infinite prime inputs giving prime values would require positive joint gcd-one density. The pinned DeepMind question asks whether infinitely many **distinct prime values** occur over all natural indices. It remains open. [Affine prime-value consequence](HosoyaJointAffinePrimeValues.lean) · [Pinned DeepMind declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

Independent modular fast doubling tested all 5,778 unordered pairs of distinct quadruples in $0\le c<3$, $0\le r<4$, $1\le d\le3$, $1\le k\le3$ using $A=36$ and the primes through 10,000. Each of the 978 locally admitted pairs had a nonexceptional witness in the sample. In all 4,800 empty cases every observed witness divided 36.

## Sources and replay

Use Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb`, and the external Bombieri–Vinogradov proof `7a1748306e026825ed6a5555516cc2f28989b2ac`. Follow the shifted gcd law’s replay command with `module=HosoyaOrdinaryJointPrimeSupport`. The notebook’s earlier joint residue estimates concern prescribed sequence values modulo prime powers. Jha and Sanna study a single Fibonacci gcd at shifted prime inputs. [Replay environment](ShiftedPrimeGcdLaw.md) · [Earlier joint residue theorem](HosoyaJointPrimeMass.lean) · [Jha and Sanna](https://arxiv.org/abs/2204.05161) · [Bombieri–Vinogradov proof](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/Solution.lean)

A fresh build and independent kernel replay covered 71 proof modules and one separate audit naming all 43 new public theorems. All 231 axiom reports used only `propext`, `Classical.choice`, and `Quot.sound`. The 285 compiler-resolved Formal Conjectures sources matched the pin. All 916 external source hashes matched the independently checked closure.

On November 29, 2026, the live DeepMind declaration matched the pinned blob `5d698657ce6cc0bce098641722c9db16e9a70ab7`. Searches of the DeepMind issue and PR, Open Math Agents and 22,513 Left to Solve records found no matching simultaneous gcd support criterion. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Formalization PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

Codex assisted with the formalization.
