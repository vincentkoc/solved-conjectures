# Exponential correction to the fixed divisor of paired Cunningham prefixes

For length $k$, let $D_k$ be the greatest common divisor of the products of both Jones prefixes over all sufficiently large prime seeds. Write $A_k$ for the part of $k!$ supported on odd primes $p$ for which $2$ has order $p-1$ modulo $p$:
$$
A_k=\prod_{\substack{p\le k\\ \operatorname{ord}_p(2)=p-1\\p>2}}p^{v_p(k!)} .
$$
The integer $A_k$ divides both $k!$ and $D_k$. For $k\ge1$ the quotient satisfies the unconditional bound
$$
 \left|\log(D_k/A_k)-Bk\right|\le 42\sqrt{k}\,\bigl(1+\log(k+1)\bigr),
 \qquad B=\sum_{\substack{p>2\\\operatorname{ord}_p(2)=p-1\\
 \operatorname{ord}_{p^2}(2)\ne p-1}}\frac{\log p}{(p-1)^2}.
$$
In particular $(D_k/A_k)^{1/k}\to e^B$. The term $p=3$ gives $B\ge\log(3)/4$. If $B_R$ keeps just $p\le R$, then $0\le B-B_R\le4(1+\log R)/R$ for $R\ge2$. These estimates require no density assumption on the base-two primitive-root primes. [Fixed divisor and its valuation](PairedPrefixFixedDivisor.md) · [Divisibility](CunninghamPrimitiveFactorialPart.lean) · [Effective error](CunninghamFactorialGrowthRate.lean) · [Limits](CunninghamFactorialExcessGrowth.lean) · [Constant and tail](CunninghamLiftingConstant.lean)

At a primitive-root prime set $m=\lfloor k/(p-1)\rfloor$. The exponent of $D_k$ is $m$ if the order stays $p-1$ modulo $p^2$, and $m+v_p(m!)$ otherwise. Legendre’s formula gives $v_p(k!)\le m$. The base-$p$ digit sum bounds the error in replacing $v_p(n!)$ by $n/(p-1)$ for every $n\le k$. Hence the lifting primes contribute the displayed summands in the coefficient of $k$. [Local formula](CunninghamPairedLocalExponent.lean) · [Digit-sum bound](CunninghamFactorialValuationWindow.lean) · [Local approximation](CunninghamFactorialLocalError.lean)

Above $R=\lfloor\sqrt{k}\rfloor+1$, the difference of the two exponents is bounded by $\lfloor k/(p-1)\rfloor-\lfloor k/p\rfloor$. Summing this nonnegative difference over all integers above $R$ telescopes to at most $\lfloor k/R\rfloor$. Below $R$, Chebyshev’s upper bound for the sum of $\log p$ controls the accumulated digit-sum errors. The tail of $B$ is bounded by telescoping $(1+\log t)/t$. [Large-prime estimate](CunninghamFactorialHyperbola.lean) · [Summed estimates](CunninghamFactorialLogComparison.lean) · [Tail majorant](CunninghamLiftingWeightTail.lean) · [Two-cutoff estimate](CunninghamFactorialRemainder.lean)

The ratio measures unavoidable prime factors across both prefixes. Jones asks for infinitely many prime seeds yielding prime terms through a prescribed length and a composite term immediately after it, for each kind separately. Those infinitude statements remain open. The local primitive-root obstruction already occurs in work of Stones. [Pinned Jones declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Stones, *On prime chains*](https://arxiv.org/abs/0908.2166)

## Checks and replay

An integer sieve found 9,701 odd primitive-root primes up to 300,001. The partial sum was $0.44272920$. At $k=200,2000,20000,200000$, the values of $\log(D_k/A_k)/k$ were $0.49722104$, $0.44565308$, $0.44281996$ and $0.44250767$, respectively. Every computed factorial exponent was bounded by the fixed-divisor exponent.

Lean 4.33.1 rebuilt and independently kernel-replayed 23 notebook modules including the declaration audit. All 94 reports, covering 46 named declarations, used at most `propext`, `Classical.choice` and `Quot.sound`. Two reports were axiom-free. All 285 compiler-resolved Formal Conjectures sources matched the pinned commit, including top-level imports.

The pinned Cunningham source matched the live DeepMind file. The host search returned the statement issue and its two formalization PRs. Open Math Agents returned eleven linked Cunningham reductions, and the Left to Solve scan of 26,267 solved entries identified three reductions of the prime-chain questions. The notebook's valuation formula and rough-prefix counting results cover other endpoints. The fixed-divisor growth formula and its effective error are the conclusions here. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Canonical formalization](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/25441) · [Valuation formula](https://github.com/vincentkoc/solved-conjectures/pull/788) · [Rough-prefix count](https://github.com/vincentkoc/solved-conjectures/pull/867) · [Left to Solve](https://www.lefttosolve.com/api/solved?source=deepmind)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamFactorialExcessGrowth)
~~~

Codex assisted with the formalization.
