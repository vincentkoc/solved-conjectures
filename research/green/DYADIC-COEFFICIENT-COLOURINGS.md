# Green 21. Rado colourings at arbitrary dyadic scales

Fix the arity $k$ and an upper bound $B$ on the absolute odd parts of the nonzero integer coefficients. There is a single colour budget for all equations in this class over the positive integers and all their reductions modulo $2^r$. Exponents, signs and repetitions may vary without bound. [Pinned Green 21](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/21.lean)

Take $L$ with $B(B+1)^{\max(k-1,0)}<2^L$. A budget of $(4^k+1)2^L$ suffices. In the integer setting, the coefficients must have no nonempty zero subsum. The colouring then avoids all positive monochromatic solutions. In the residue ring every monochromatic solution has every coordinate divisible by $2^{r-d}$, where $d$ is the original capped maximum subsum depth. It suffices that the residue coefficients **admit** integer lifts with the stated odd-part bound. When $k>0$ and all coefficients are signed powers of two, one may take $L=k$, giving $8^k+2^k$ colours. The unrestricted conjectures leave the odd parts unbounded.

## Controlling cancellation

For integer lifts $a_i$, let $v$ denote dyadic order on nonzero integers. A more general sufficient condition is that every nonempty subsum $s_I=\sum_{i\in I}a_i$ be nonzero and satisfy $v(s_I)<v(a_i)+L$ for every $i\in I$. The threshold depends on cancellation within subsums and permits arbitrarily high orders. A zero subsum immediately gives $d=r$ in the modular assertion.

To establish the condition under the odd-part bound, start a partial sum at any $a_i$ in $I$. While an unused coefficient has order at most that of the current partial sum $s$, add it. Since $2^{v(s)}\le |s|$, this can multiply $|s|$ by at most $B+1$. All intermediate sums are nonzero. At termination the remaining terms have strictly higher order, so the terminal order equals $v(s_I)$. At most $k-1$ additions give
$$2^{v(s_I)}\le B(B+1)^{k-1} 2^{v(a_i)}.$$

## The colouring

Let $S$ be the set of orders of coefficient subsums, using zero as the harmless value for the empty sum. Colour levels greedily so two distinct levels at distance $|s-t|$ for $s,t\in S$ receive different colours. At most $|S|^2+1\le4^k+1$ colours suffice. Pair this with the odd unit of the input reduced modulo $2^L$. Over the integers the recursion colours all levels simultaneously. Over the residue ring it suffices to colour levels below $r$.

Group the nonzero coordinates of a monochromatic tuple by their common order $v$. In a group $I$ write $x_i=2^v u_i$. All $u_i$ agree low down with the same odd integer $w$. The error in $\sum_{i\in I}a_i u_i-ws_I$ is divisible by $2^{v(s_I)+1}$. Thus the group contribution has order precisely $v+v(s_I)$. Distinct groups have distinct contribution orders by the level colouring, so the least order survives in the total. Over the integers the total is nonzero. A zero total modulo $2^r$ forces every contributing group to have order at least $r$. The capped order of its coefficient subsum is at most $d$, giving the stated coordinate divisibility.

## Scope and sources

Milićević posed the unrestricted 2-adic problem as Conjecture 11.1 in the collection edited by Ellis and Johnson. Fox and Kleitman proved the integer three-variable bound of 24 and posed a modular analogue over prime fields. Golowich determined the exact degree of regularity for a particular signed power-of-two equation in every arity. The present argument gives a common upper bound over the whole bounded-odd-part class and the original depth-sensitive conclusion in the residue rings. [Milićević, Conjecture 11.1](https://arxiv.org/pdf/2310.18163) · [Fox and Kleitman](https://web.stanford.edu/~jacobfox/publications) · [Golowich](https://arxiv.org/abs/1404.3384)

The Open Math Agents developments include the three-variable integer result, a reduction from the general 2-adic conjecture using compactness, and a reduction over primes containing a bounded signed-height result. The integer colouring here is explicit through a recursion on valuation levels. For example the coefficient magnitudes may occupy arbitrarily separated powers of two. [Three-variable bound](https://github.com/lefttosolve2/open-math-agents/pull/3428) · [2-adic reduction](https://github.com/lefttosolve2/open-math-agents/pull/130088) · [Prime-modulus reduction](https://github.com/lefttosolve2/open-math-agents/pull/18683) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1556)

## Verification

Lean 4.33.1 independently rebuilt and kernel-replayed 13 modules. All 57 named axiom reports matched the development reports and used only axioms among `propext`, `Classical.choice` and `Quot.sound`. The host comparison checked the original `RadoCondition`, `minColours`, capped `maxDepth`, both declarations and the signed-power consequences. The inventory covered 282 pinned upstream sources and 1,410 object components. Finite tests covered 1,223 coefficient multisets, including 641 full-depth cases. In the remaining cases all 759,764 monochromatic tuples were checked, including 1,774 solutions containing a zero coordinate.
