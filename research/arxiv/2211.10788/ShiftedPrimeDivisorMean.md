# Mean number of common prime divisors at shifted prime inputs

Let $U_n=2F_n+F_{n+2}$, the upper Hosoya diagonal. Fix integers $c\ge0$ and $d\ge1$. For a prime $p$, count the **distinct** primes dividing both $p+c$ and $U_{r+d(p+c)}$. Write $A_x(c,r,d)$ for the average of this count over the primes $p\le x$.

For each prime $q$, let $z(q)$ denote its Fibonacci rank of apparition and $M_q=qz(q)$. Define
$$
a_q(c,r,d)=\frac{1}{\varphi(M_q)}
\#\{0\le u<M_q:\gcd(u,M_q)=1,\ q\mid u+c,\ q\mid U_{r+d(u+c)}\}.
$$
The series $\mu(c,r,d)=\sum_q a_q(c,r,d)$ converges absolutely. The ordinary mean satisfies
$$
\lim_{x\to\infty}\ \max_{0\le r\le\lfloor\sqrt{x}\rfloor}|A_x(c,r,d)-\mu(c,r,d)|=0.
$$
In particular, each fixed offset has a limit. With a varying offset the comparison value varies as well. The mean contribution from $q\ge K^2$ tends to zero as $K\to\infty$, uniformly over the same offsets after taking the upper limit in $x$. The unconditional declarations are `uniform_shifted_prime_tail`, `uniform_shifted_prime_mean`, and `shifted_prime_mean` in `Arxiv.«2211.10788».ShiftedPrimeTails`. [Ordinary-prime theorems](HosoyaOrdinaryShiftedPrimeMean.lean.in) · [Absolute convergence and uniform majorant](HosoyaShiftedDensitySeries.lean)

The earlier polynomial estimate bounds the mean uniformly over every offset. Here the linear divisor $p+c$ allows an explicit residue series and vanishing truncation error. The fixed divisibility tests include $q=2,5$ and account for the primes dividing the modulus. DeepMind's `infinitely_many_lucas_fibonacci_sum_primes` asks whether the set of distinct prime values of $U_n$ is infinite. That question remains open. [Polynomial bound](PrimeInputPolynomialFactors.md) · [Canonical definition and conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Original problem](https://arxiv.org/abs/2211.10788)

## Why the large divisors disappear

Write $p+c=qm$ and $s=dm$. For $q\ne5$ the Frobenius map either fixes the roots of the Fibonacci polynomial or swaps them. A common divisor $q$ must therefore divide one of $U_{r+s}$ and
$$B_{r,s}=U_rF_{s+1}-U_{r+1}F_s.$$
The second integer can have either sign, but $B_{r,s}\equiv4^r(-3)^s\pmod{11}$ for every $r,s$. Thus each $m$ supplies a nonzero integer obstruction with at most $2(r+dm)+9$ distinct prime factors. The pair $(m,q)$ determines $p$. This counts incidences even when a single seed supplies several prime divisors. [Frobenius identities](HosoyaShiftedFrobeniusCofactor.lean) · [Nonvanishing modulo 11](HosoyaShiftedCofactorNonvanishing.lean) · [Incidence injection](HosoyaShiftedLargeIncidence.lean)

Put $t=\lfloor x^{1/16}\rfloor$. For $q>t^{12}$ the complementary factor $m$ is at most $131072t^4$ once $x\ge c$. Summing the obstruction bound costs $O_d(t^{12})$ uniformly for $r\le\sqrt x$. For $t^2\le q\le t^{12}$ an integer-input rank bound gives $O_d((x+1)/t+t^{12})$. Both costs are $o(\pi(x))$. For $K^2\le q<t^2$, the reciprocal-totient rank tail contributes $O_d((2+\log K)/K)$ after normalization. The remaining arithmetic-progression discrepancy vanishes by Bombieri–Vinogradov at level $x^{1/4}$. Counting reduced residues at each fixed $q$ and applying the summable majorant yields the formula. [Three-range estimate](HosoyaShiftedTailEstimate.lean) · [Local counting error](HosoyaShiftedLocalResidues.lean) · [Uniform passage to the series](HosoyaShiftedPrimeMean.lean)

Jha and Sanna studied greatest common divisors of shifted primes and Fibonacci numbers. Jha and Nath studied logarithmic gcd moments for Lucas sequences at $p-1$. Mastrostefano and Sanna treated common divisors of polynomials and recurrences at integer inputs. The formula here concerns distinct factors, the initial pair $(U_0,U_1)=(1,4)$, and an offset that may grow with the prime sample. [Jha–Sanna](https://arxiv.org/abs/2204.05161) · [Jha–Nath](https://arxiv.org/abs/2207.00825) · [Mastrostefano–Sanna](https://arxiv.org/abs/1805.05114)

## Verification

Independent modular calculations tested 135,780 shifted-cofactor congruences at primes $p\le12000$. They found 9,045 common-divisor incidences in the tested cases, the largest at $q=1571$. Direct enumeration of the reduced classes through $q=137$ gave finite sums $1975497739/36168612480$ for $(c,r,d)=(1,0,1)$ and $707081/673920$ for $(3,4,3)$. These are partial sums of the density series.

The replay uses Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb`, and Jonas Whidden's prime-counting Bombieri–Vinogradov proof `7a1748306e026825ed6a5555516cc2f28989b2ac`. Set `FC` and `BV` to those pinned checkouts. [External theorem](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/Solution.lean) · [Dependency pins](../1104.1579/PrescribedTerminalPrimes.md#scope-and-replay)

~~~sh
(cd "$BV" && lake build Solution)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
module=HosoyaOrdinaryShiftedPrimeMean
proof="$snapshot/research/arxiv/2211.10788/$module.lean"
cp "$proof.in" "$proof"
bv_path=$(cd "$BV" && lake env printenv LEAN_PATH)
bv_src=$(cd "$BV" && lake env printenv LEAN_SRC_PATH)
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$2:$LEAN_SRC_PATH"
  python3 "$3/scripts/replay-research" "$4"
' sh "$bv_path" "$bv_src" "$snapshot" "$module")
~~~

A fresh build and independent LeanChecker replay covered 41 proof modules and a separate audit module naming all 41 new public theorems. The 158 axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. All 285 compiler-resolved Formal Conjectures sources matched the pin. The 916 external source hashes matched the independently replayed Bombieri–Vinogradov closure.

The live DeepMind issue and PR introduce the canonical question. Searches of DeepMind and Open Math Agents found no competing shifted-prime mean formalization, and the LTS solved feed contained no match among 21,446 records. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [LTS solved feed](https://lefttosolve.com/api/solved?source=deepmind)

Codex assisted with the formalization.
