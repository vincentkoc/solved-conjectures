# Distinct factorial residues at every start below the cube-root scale

Let $D_p(a,H)$ be the number of distinct values of $a!,\ldots,(a+H)!$ modulo $p$, where $1\le a$ and $a+H<p$. There are $H+1$ indices. For every fixed $c>2$, a set of rational primes of relative natural density one satisfies, **at every start and every span**,
$$
H+1-D_p(a,H)\ \le\ 1+\sqrt{2H^5(\log p)^c/p}.
$$
Consequently, on this same prime set the minimum of $D_p(a,H)/(H+1)$ over valid starts tends to one whenever $H\to\infty$ and $H^3(\log p)^c/p\to0$. At fixed $0<u<1/3$ and $0<\gamma<(1-3u)/2$, a density-one set of primes satisfies $D_p(a,H)\ge H(1-p^{-\gamma})$ simultaneously for $H\le p^u$. Density here means counting primes through $X$ and dividing by $\pi(X)$. [Explicit loss and power range](Erdos478UniformWindowImages.lean) · [moving-window limit](Erdos478MovingWindowLimit.lean)

The additive one is necessary. A quadratic gap already gives a repeated pair in a span of two whenever $p>5$ and 5 is a quadratic residue modulo $p$. For example, $2!\equiv4!\pmod {11}$. The earlier all-start bound allowed at most one pair at spans satisfying $H^5(\log p)^c\le p$ for $c>3$. Counting several pairs extends the range in which the image is asymptotically full. The earlier mean over starting positions gives a different quantifier. [Quadratic witness](NOTES.md) · [one-pair bound](SeparatedFactorialCollisions.md) · [mean over starts](TypicalFactorialWindows.md)

## Charging every pair of collisions

Write $E_p(a,H)$ for the number of unordered equal-factorial pairs in the window. Use the positive integer certificate $C_{K,S}$ from the earlier spacing proof, the product of absolute translated gap resultants for lengths through $K$ and starting offsets through $S$. An identical constraint paired with itself contributes the factor 1.

1. Let $f,g\in\mathbb Z[X]$ with $f$ monic. If $C$ is a set of distinct common roots modulo a prime $p$, then $p^{|C|}$ divides the absolute integer resultant. A padded Vandermonde evaluation matrix has determinant invertible modulo $p$. Its product with the Sylvester matrix has $|C|$ rows divisible by $p$. This proof in Lean specializes the classical modular-gcd resultant bound of Domingo Gomez, Jaime Gutierrez, Álvar Ibeas and David Sevilla. [Matrix argument](Erdos478RootValuationMatrix.lean) · [common-root theorem](Erdos478CommonRootPower.lean) · [Gomez et al., *Common factors of resultants modulo p*](https://doi.org/10.1017/S0004972708001275)
2. Orient two distinct factorial collisions by their starts. Fix the two lengths $k,\ell$ and start difference $t$. Each admissible first start gives a distinct common root modulo $p$. The signature and first start recover both collisions, including ties of starting indices. Thus any finite set $F$ of collisions of length at most $K$ whose starts have diameter at most $S$ satisfies $p^{\binom{|F|}{2}}\mid C_{K,S}$. For a single span $H\le K$, this gives $\binom{E_p(a,H)}2\le v_p(C_{K,K})$. [Signature powers](Erdos478SignaturePowers.lean) · [finite collection](Erdos478WindowSecondMoment.lean) · [window valuation](Erdos478WindowEnergyValuation.lean)
3. Put $w(p,h)=v_p(C_{2h,2h})/h^5$ and $B(p,X)=\sum_{2^j\le X}w(p,2^j)$. Factoring the certificate and using its logarithmic size estimate gives, for any finite prime set $Q$ and integer $X\ge2$,
   $$
   \sum_{p\in Q} B(p,X)\log p\le \frac{384}{\log 2}(\log X)^2.
   $$
   For all windows at $p$, $\binom{E_p(a,H)}2\le H^5 B(p,p)$. Applying the budget above $\sqrt X$ and the Chebyshev lower bound for $\pi(X)$ shows that $pB(p,p)\le(\log p)^c$ on a density-one set for each $c>2$. Finally $H+1-D_p(a,H)\le E_p(a,H)$ and $(E-1)^2\le2\binom E2$ for $E\ge1$. [Valuation budget](Erdos478ValuationLogBudget.lean) · [dyadic sum](Erdos478DyadicWindowBudget.lean) · [exception count](Erdos478MomentPrimeCount.lean) · [density](Erdos478MomentPrimeDensity.lean) · [all spans at once](Erdos478SimultaneousWindowMoments.lean)

Repeated signatures genuinely occur. At $p=23$, lengths $(10,4)$ and start difference 3 yield the two first starts 1 and 11. Lean proves $23^2$ divides this individual resultant. A separate integer determinant calculation gives its absolute value $969858614596$ and $v_{23}=2$. An exhaustive arithmetic check also verified the window valuation at all 28,022 valid positive windows with $1\le H\le7$ and prime $p\le201$, including 82 with positive binomial moment. [Kernel-checked example](Erdos478GrowingWindowMoments.lean)

## Growing deficits at the same primes

For any positive modulus $m$ and sequences $0<s_n<1$, $0\le b_n<1$, there are strictly increasing primes $p_n\equiv1\bmod m$ with all four properties at stage $n$.

- For each $2\le k\le n+1$, exactly $k$ positive upper endpoints below $p_n$ give a factorial collision of length $k$.
- At least $\binom{n+2}{2}-1$ nonzero residues are missing from the **whole** factorial image.
- Distinct collisions of length at most $n+1$ have starting indices at distance greater than $p_n^{s_n}$.
- Every valid window obeys $p_n^{b_n}\binom{E_{p_n}(a,H)}2\le H^5$.

For example, both exponents may be $1-1/(n+2)$. For fixed stage, modulus and exponents, the witness count in $(X^\alpha,X]$ is at least $X^\alpha$ for every fixed $0<\alpha<1$ and all sufficiently large integer $X$. The budget excludes at most $384X^b(\log X)^2/(\log 2)^2$ primes with $p^bB(p,p)>1$. Removing these from the earlier fixed-parameter witnesses preserves the stated count. The construction gives no upper bound on the $n$th chosen prime. [Power exceptions](Erdos478PowerMomentExceptions.lean) · [witness counts](Erdos478SaturatedMomentPrimes.lean) · [joint sequence](Erdos478GrowingWindowMoments.lean)

## Scope and sources

DeepMind's declaration asks for the limit $1-1/e$ of the **full** factorial image size divided by $p$ along all primes. It uses precisely the indices $1\le i<p$. That limit remains open. The short-window estimates concern the same function restricted to $[a,a+H]$. The sequence result uses the entire canonical image but supplies a deficit lower bound in the stage index. Klurman and Munsch study the gap polynomials, the mean global deficit and short-interval images. Grebennikov, Sagdeev, Semchankau and Vasilevskii give further image bounds. The contribution here is the valuation-weighted collision count and its simultaneous consequences. [Pinned target](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean) · [Klurman–Munsch](https://www.numdam.org/articles/10.5802/jtnb.974/) · [Grebennikov et al.](https://doi.org/10.4171/RMI/1422)

The live DeepMind records concern statement work. The Left to Solve target is open. Searches of Open Math Agents by exact declaration and factorial residues returned no matching proof. The earlier notebook entries address the one-pair threshold and the distribution among starts. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4078) · [Left to Solve](https://www.lefttosolve.com/p/Erdos478.erdos_478) · [Open Math Agents search](https://github.com/lefttosolve2/open-math-agents/issues?q=is%3Apr+%22factorial+residues%22) · [one-pair result](https://github.com/vincentkoc/solved-conjectures/pull/478) · [starting-position result](https://github.com/vincentkoc/solved-conjectures/pull/434)

With the pinned Lean 4.33.1 Lake environment active, pass `Erdos478GrowingWindowMoments` to the notebook’s [replay runner](../../../scripts/replay-research). Its dependency closure contains 103 notebook modules, all independently replayed. A direct import of the pinned statement checked 16 comparisons. The axiom audit covered all 56 public declarations, which use only `propext`, `Classical.choice` and `Quot.sound`.
