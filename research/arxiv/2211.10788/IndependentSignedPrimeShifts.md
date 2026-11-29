# Exact gcds at independent shifts of a prime input

Write $U_n=F_n+L_{n+1}=2F_n+F_{n+2}$. For any finite list of tests $(c,b,d,k)$ with $c\in\mathbb Z$, $b\ge0$ and $d,k>0$, consider the primes $p$ at which **every** equation
$$
\gcd(|p+c|,U_{b+dp})=k
$$
holds. The count through $x$ divided by $\pi(x)$ has a limit. Positivity of that limit, infinitely many common prime witnesses, and the finite condition below are equivalent. The forward theorem required $c\ge0$ and $b\ge dc$. Here $c$ may be negative, and $b$ is independent of $dc$. In particular the tests apply to $U_p$ itself for every finite set of shifts. [Unconditional declarations](HosoyaOrdinaryIndependentShifts.lean.in) · [Forward theorem](JointPrimeGcdSupport.md)

Let $S$ contain zero and the distinct signed shifts $c$. Choose $A>0$ such that $A\mid F_A$, $k^2\mid A$ for each target, and every prime at most $|S|$ divides $A$. Some $0\le a<A$ coprime to $A$ must satisfy $\gcd(A,|a+c|,U_{b+da})=k$ for all tests. If no such unit exists, every actual prime witness divides $A$, including witnesses where $p+c\le0$. The Lean theorem supplies a factorial $A$ for every finite family. [Finite support criterion and exceptions](HosoyaIndependentShiftSupport.lean)

## A thousand translates of the same term

For $N=2(h+2)$, the simultaneous event $\gcd(|p-i|,U_{b+dp})=1$ for $0\le i<N$ has positive density exactly when some $a<N!$ satisfies $\gcd(a,N!)=\gcd(U_{b+da},N!)=1$. Indeed, if $q\mid N!$ divides the term then $q\le N$, and the translate $i=a\bmod q$ detects it. Conversely a term coprime to $N!$ passes every clipped gcd-one test. The density theorem controls the remaining common primes above $N$. [Complete-window theorem](HosoyaPrecedingPrimeWindow.lean)

At the original index $b=0,d=1$, the residue $a=1049$ passes at $N=1000$. Thus a positive proportion of ordinary primes $p$ have $U_p$ coprime to every integer from $p-999$ through $p$. The certificate evaluates both gcds with $1000!$ in the kernel. Independent direct evaluation found 20 actual prime witnesses through 5,000, beginning with 1049, 1289 and 1481. [Kernel certificate](HosoyaThousandPrecedingShifts.lean)

## Controlling the signed index

For $q\mid |p+c|$ and $p>|c|$, write $p+c=qv$. Then $b+dp=z+q(dv)$ with $z=b-dc$, which can have either sign. Extend $U$ by its recurrence to integer indices. Frobenius at a prime $q\ne5$ sends $U_{z+qm}$ modulo $q$ either to $U_{z+m}$ or to $(-1)^mU_{z-m}$. The proof lifts all three indices to the forward sequence using a common multiple of their periods and identifies the reflected cofactor exactly. The product $|U_{z+m}U_{z-m}|$ is nonzero and has at most $2(|z|+m)+6$ distinct prime factors. This bounds the contribution from large $q$ by counting the complementary divisor $v$. Direct recurrence computations agreed with the signed Frobenius alternatives in 31,512 cases. [Bilateral cofactor](HosoyaBilateralFrobeniusCofactor.lean) · [Signed Frobenius](HosoyaSignedFrobenius.lean) · [Factor bound](HosoyaSignedCofactorSize.lean) · [Incidence bound](HosoyaIndependentShiftIncidence.lean)

At a finite return modulus $M$, take $C=c\bmod M$ in $[0,M)$ and $R=b+d(M-C)$. The positive translate has index $R+d(p+C)=b+dp+dM$, so the two families have identical divisibility tests for every divisor of $M$. This transports the small and middle prime estimates. The signed large-prime bound then makes the error from clipping arbitrarily small in relative prime density. For positivity the earlier uniform lower bound on passing forward families remains bounded away from zero as $M$ varies because both their numbers of shifts and their sums of strides plus one range over finite sets. [Finite translation](HosoyaSignedFiniteTranslate.lean) · [Tail estimate](HosoyaSignedPrimeTailEstimate.lean) · [Density limit](HosoyaSignedGcdMass.lean) · [Positive lower bound](HosoyaSignedGcdLocalMass.lean)

For prime values on $U_{b+dp}$, every fixed collection of integer translates must have positive simultaneous gcd-one density if there are infinitely many such values. Indeed, for $p>\max |c|$ each $|p+c|$ is positive and smaller than $U_{b+dp}$. The all-index conjecture asks whether infinitely many $n$ have $U_n$ prime. These gcd conditions do not resolve that conjecture. Jha and Sanna prove a density and a positivity criterion for $\gcd(p-1,F_{p-1})$, using the ordinary Fibonacci sequence. [Affine prime-value implication](HosoyaIndependentAffinePrimeValues.lean) · [Canonical declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Primary Hosoya paper](https://arxiv.org/abs/2211.10788) · [Jha and Sanna](https://arxiv.org/abs/2204.05161)

## Replay and sources

Use Lean 4.33.1, Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474, Formal Conjectures at f606af160664c5a10952e9a957b100a1cd45bbeb and the external Bombieri–Vinogradov proof at 7a1748306e026825ed6a5555516cc2f28989b2ac. Follow the shifted gcd replay command with `module=HosoyaOrdinaryIndependentShifts`. [Replay environment](ShiftedPrimeGcdLaw.md) · [Bombieri–Vinogradov proof](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/Solution.lean)

A fresh source build and independent kernel replay covered 84 proof modules and a separate audit naming all 44 new public theorems. All 253 axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. The 285 compiler-resolved Formal Conjectures source blobs matched the pin. All 916 external source hashes matched the independently replayed Bombieri–Vinogradov closure.

On November 29, 2026, the live DeepMind source matched the pinned blob `5d698657ce6cc0bce098641722c9db16e9a70ab7`. The two DeepMind issue/PR matches concern the all-index question. No matching signed-offset or preceding-window result appeared in the Open Math Agents searches or the 22,751 Left to Solve records. The personal notebook had the forward family, shifted law and joint sequence-value estimates. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Formalization PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Forward support result](https://github.com/vincentkoc/solved-conjectures/pull/704) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

Codex assisted with the formalization.
