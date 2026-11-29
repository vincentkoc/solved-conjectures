# Rational heights of factorial collision starts

Let $p$ be prime. A collision of gap $k$ starts at $i$ if $1\le i<i+k<p$ and $i!\equiv(i+k)!\pmod p$. Call integers $a,b$ a lift of $i$ if $b\ge1$ and $a\equiv bi\pmod p$. There is no coprimality condition. For every real $c>3$, a set of primes of ordinary relative density one satisfies
\[
             (1+|a|)\,b\,k^2 > \frac{p}{(\log p)^c}
\]
**simultaneously for every collision and every lift**. Density is taken relative to $\pi(X)$. The logarithm is natural. [Density theorem](Erdos478NaturalStartHeights.lean) · [positive-index collision](Erdos478SpacingCertificate.lean)

For every fixed gap cutoff $K$ and every $u<1/2$, at sufficiently large primes in this set all lifts of starts with $k\le K$ have $\max(|a|,b)>p^u$. Dirichlet approximation supplies a lift of **every** residue with $\max(|a|,b)\le\lfloor\sqrt p\rfloor$. More precisely, given $m\ge1$, it supplies $1\le b\le m$ and $(m+1)|a|\le p$. [Power bounds](Erdos478RationalStartExponents.lean) · [Dirichlet upper bound](Erdos478RationalStartLift.lean)

At gap two, every prime satisfies $p\le5\max(|a|,b)^2$ for every lift. Indeed, $p$ divides the nonzero integer $a^2+3ab+b^2$. Equality holds at $p=5$, $i=a=b=1$, where $1!\equiv3!$. At $p=61$, the collision starting at 16 has minimum height four, realized by $a=3,b=4$ with norm 61. [All-prime bound and exact examples](Erdos478QuadraticStartHeight.lean)

## Injective anchored windows

Take a positive start $s$ and a span $H$ with $s+H<p$. If $a\equiv bs\bmod p$, every collision inside $[s,s+H]$ has a lift whose numerator is $a+jb$ for some $0\le j\le H$. At every prime satisfying the density theorem,
\[
   (1+|a|+bH)bH^2(\log p)^c\le p
   \quad\Longrightarrow\quad
   \bigl|\{x!\bmod p:s\le x\le s+H\}\bigr|=H+1 .
\]
For $s=1$, the sufficient condition simplifies to $3H^3(\log p)^c\le p$ for $H\ge1$. Consequently all $H\le p^u$ with $u<1/3$ eventually give injective positive prefixes on these primes. The earlier uniform result bounded the loss at every start and allowed a repeat. The rational lifting criterion identifies starts for which the loss is exactly zero. [Finite injectivity](Erdos478AnchoredWindowInjectivity.lean) · [density-one image theorem](Erdos478RationalWindowLaw.lean) · [previous uniform bound](https://github.com/vincentkoc/solved-conjectures/pull/490)

## Proof and exceptional primes

For $k\ge2$, form the integer
\[
     F_k(a,b)=\prod_{j=1}^k(a+jb)-b^k .
\]
Homogeneity and the factorial identity give $p\mid F_k(a,b)$ for every lift of a collision start. Over $\mathbb Q$, vanishing would make $a/b$ a rational root of the translated monic irreducible gap polynomial of degree $k$. Thus $F_k(a,b)\ne0$. Its absolute value is bounded by $2(|a|+bk)^k$. [Homogeneous evaluation](Erdos478HomogeneousStartForm.lean) · [norm bound](Erdos478RationalStartNorm.lean)

Group denominators and gaps in dyadic intervals with lower endpoints $B,K$. Under $(1+|a|)bk^2\le R$, it suffices to take $|a|\le\lfloor R/(BK^2)\rfloor$, $b\le2B$, $k\le2K$. Multiply the positive norms in each covering box, omitting gap one. The resulting positive integer $C_R$ is divisible by every exceptional prime. Lean proves
\[
 C_R\le(10R+2)^{32R(\lfloor\log_2 R\rfloor+1)^2},\qquad
 \log C_R\le\frac{768}{(\log 2)^2}R(\log X)^3
 \quad(0\le R\le X,\ X\ge2).
\]
Here the integer logarithm at zero is zero. Summing $\log p$ over exceptional primes above $\sqrt X$, then applying the Chebyshev lower bound for $\pi(X)$, gives the ordinary density result. For $0\le e\le1$, the number of primes through $X$ having a lift with $(1+|a|)bk^2\le p^e$ is at most $768X^e(\log X)^3/(\log 2)^3$. [Box product](Erdos478RationalStartBox.lean) · [dyadic certificate](Erdos478StartHeightCertificate.lean) · [size](Erdos478StartCertificateBudget.lean) · [prime count](Erdos478StartHeightPrimeCount.lean) · [power exceptions](Erdos478PowerStartHeights.lean)

## A sequence with growing global deficit

Fix $m\ge1$ and choose exponents $0<s_n<1$, $0\le b_n,e_n<1$. There are strictly increasing primes $p_n\equiv1\bmod m$ with all of the following properties at stage $n$.

- Each $2\le k\le n+1$ has exactly $k$ canonical collision endpoints. At least $\binom{n+2}{2}-1$ nonzero residue classes are missing from the full factorial image.
- Distinct collisions of lengths at most $n+1$ start more than $p_n^{s_n}$ apart. In each valid span $H$, if $E$ counts unordered equal-factorial pairs, then $p_n^{b_n}\binom E2\le H^5$.
- Every lift of every collision start satisfies $(1+|a|)vk^2>p_n^{e_n}$, where $v$ is the positive denominator. Every anchored window with $(1+|a|+vH)vH^2\le p_n^{e_n}$ has all $H+1$ residues distinct.

For each fixed stage and each $0<\alpha<1$, at least $X^\alpha$ witnesses occur in $(X^\alpha,X]$ for all sufficiently large $X$. The power-exception estimate permits their removal from the preceding completely split prime family. This gives growth in the stage index without specifying a cutoff for the $n$th prime. [Witness counts](Erdos478SaturatedStartHeights.lean) · [single prime sequence](Erdos478GrowingHighCollisionStarts.lean)

## Scope and sources

DeepMind asks whether the **whole** canonical image divided by $p$ tends to $1-1/e$ along all primes. Its domain is $1\le i<p$. The density-one theorem concerns where collisions start, and the sequence theorem gives a lower bound on the whole-image deficit. The all-prime global limit remains open. Klurman and Munsch use gap polynomials for factorial image and deficit estimates. The notebook previously used translated resultants to separate two collisions and to control the number of pairs in a window. Here a single collision and its rational lift give a homogeneous integer with a different exceptional-prime bound. Historical priority for this simultaneous lifting result is unestablished. [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean) · [Klurman and Munsch](https://www.numdam.org/articles/10.5802/jtnb.974/) · [Grebennikov et al.](https://doi.org/10.4171/RMI/1422) · [prior separation](SeparatedFactorialCollisions.md)

The live DeepMind records cover the canonical statement. Left to Solve lists the open problem. Searches of Open Math Agents and the personal notebook found no matching rational-lift theorem. An independent enumeration checked the divisibility and Dirichlet witnesses for all 3,186 collisions with $2\le k\le10$ at primes through 2,500, including all 353 gap-two collisions. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4078) · [Left to Solve](https://www.lefttosolve.com/p/Erdos478.erdos_478) · [Open Math Agents search](https://github.com/lefttosolve2/open-math-agents/issues?q=is%3Apr+%22factorial+residues%22)

For the pinned Lean 4.33.1 environment, pass `Erdos478GrowingHighCollisionStarts` to the [replay runner](../../../scripts/replay-research). The closure contains 113 notebook modules, including 15 introduced here. The direct audit imports the original upstream statement and checks 19 comparisons and edge cases. Of the 59 new public declarations, two are axiom-free and the others use a subset of `propext`, `Classical.choice` and `Quot.sound`.
