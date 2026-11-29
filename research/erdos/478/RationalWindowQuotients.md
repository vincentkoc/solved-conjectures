# Factorial quotients in rationally anchored windows

Let $p$ be prime. Start a window of span $H$ at $s=\lfloor mp/q\rfloor$ for a reduced fraction $0<m/q<1$, with $q<p$ and $s+H<p$. The entries are the actual residues $(s+i)!\bmod p$, $0\le i\le H$. Each ordered pair of indices determines a quotient, with the later index permitted in either position. [Rational starts](Erdos478RationalAnchorFloors.lean) · [actual quotients](Erdos478CanonicalAnchorQuotients.lean)

Fix $\alpha,\beta\ge0$ with $e=4\alpha+5\beta<1$. Outside a single set of primes of relative natural density zero, **all quotient equalities across all these windows are exactly the equalities of their rational representatives**, simultaneously for $q\le\lfloor p^\alpha\rfloor$ and $H\le\lfloor p^\beta\rfloor$. The representative is explicit below. If $e>0$, at most $(1+54/e)X^e+1$ primes up to $X\ge2$ belong to the exceptional set. [Rational criterion](Erdos478AccidentalQuotientCollisions.lean) · [polynomial prime count](Erdos478PowerQuotientWindows.lean)

## Intersections and the canonical factorial image

At every good prime, choose **any** prime $\ell$ and $v>0$ and restrict to denominators satisfying $v_\ell(q)=v$. A nonidentity ordered quotient identifies the window and both indices. Each window has $H+1$ distinct entries. After arbitrary independent nonzero multiplicative rescalings, two distinct windows share at most one image value. Two different scalings of the same window also share at most one. The exceptional set is independent of $\ell$, $v$, the chosen windows and the multipliers. [Uniqueness of oriented quotients](Erdos478FactorialQuotientRecovery.lean) · [intersection argument](Erdos478ScaledFactorialWindows.lean) · [good-prime specialization](Erdos478AccidentalQuotientCollisions.lean)

For $M$ distinct windows from one such class, the union of their rescaled images has at least $M(H+1)-\binom M2$ values. In particular, let $D$ be the cardinality of the union **without rescaling**, evaluated by the host's natural-number expression $k!\bmod p$. With $Q$ the denominator cutoff, Lean proves
\[
  2\bigl(M(H+1)-D\bigr)\le M(Q^2-1).
\]
The proof counts at most $Q^2$ possible anchors and charges at most one coincidence per pair of windows. For $\alpha=1/20$, $\beta=3/20$ and $H=\lfloor p^{3/20}\rfloor$, the missing fraction in every nonempty selection is at most $1/(2p^{1/20})$. The bound holds outside $O(X^{19/20})$ primes through $X$. All these indices belong to $[1,p)$ whenever the stated window-end condition holds. [Rescaled unions](Erdos478UnionOfRationalWindows.lean) · [canonical images, index inclusion and missing count](Erdos478CanonicalRationalWindowImages.lean)

## Rational coordinates and exceptional primes

Put $t=q-(mp\bmod q)$. Then $q(s+1)\equiv t\bmod p$, $0<t<q$ and $\gcd(t,q)=1$. For a forward quotient from offset $i$ to $i+h$, let $x=t+qi$. Its rational representative is
\[
     R(q,x,h)=\frac{x(x+q)\cdots(x+(h-1)q)}{q^h}.
\]
Use its reciprocal for the opposite direction and 1 for a diagonal pair. The numerator is coprime to $q$. Within a class with $v_\ell(q)=v>0$, the sign of the $\ell$-adic valuation identifies the direction and its absolute value is $hv$. The reduced denominator then identifies $q$. For fixed $q,h>0$ the numerator increases strictly with $x$, which recovers $t$ and $i$. This explains the valuation condition on uniqueness. Without it $(1/2)(3/2)=3/4$ is a persistent identity between two different denominators. Lean verifies the concrete equality $8!/6!\equiv4!/3!\equiv4\bmod13$. [Recovery over the rationals](Erdos478RationalQuotientCoordinates.lean) · [direction and determinants](Erdos478OrientedQuotientDeterminants.lean)

For the density bound, collect all oriented labels with $q\le Q$, $x\le QH$ and $1\le h\le H$, together with the identity. There are at most $1+2Q^2H^2$. For each pair whose rational representatives differ, take the integer cross determinant. It is nonzero and its absolute value is at most $(2QH)^{2H}$. A modular collision at valid factorial indices forces $p$ to divide this determinant. Summing $v_p(|\Delta|)\log p$ over primes and pairs costs at most
\[
       (1+2Q^2H^2)^2\,2H\log(2QH).
\]
Ordinary relative density zero follows for any nondecreasing, eventually positive cutoffs with this cost $o(X)$. For the power cutoffs, split the primes at $X^e$ to obtain the explicit polynomial count. There is also an every-prime bound within every fixed positive valuation class as soon as $p>(2QH)^{2H}$ with $Q,H\ge1$. [Determinant height](Erdos478QuotientDeterminantHeights.lean) · [finite labels](Erdos478FiniteAnchorQuotients.lean) · [valuation budget](Erdos478AnchorQuotientBudget.lean) · [relative density](Erdos478RationalQuotientPrimeCount.lean)

## Scope, sources and checks

Earlier notebook results control individual rationally anchored images, successive quotients on arbitrary selected indices and the joint image at the two endpoints. This theorem controls all ordered index pairs across a collection of separated windows, including intersections after independent rescalings. Bourgain, Garaev, Konyagin and Shparlinski study multiplicative congruences with short-interval variables. Grebennikov, Sagdeev, Semchankau and Vasilevskii give lower bounds for factorial images modulo primes. The pinned Erdős conjecture asks for the global asymptotic $|A_p|/p\to1-1/e$ along all primes. Its status remains open. Searches of the DeepMind and Open Math Agents trackers found no matching rational-window quotient theorem. Historical priority is unestablished. [Earlier anchored windows](RationalFactorialStarts.md) · [successive quotients](FactorialQuotientSpacing.md) · [two-ended images](TwoEndedFactorialImages.md) · [multiplicative congruences](https://arxiv.org/abs/1210.6429) · [factorial image bounds](https://doi.org/10.4171/rmi/1422) · [pinned Erdős statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean) · [Left to Solve](https://www.lefttosolve.com/p/Erdos478.erdos_478)

Independent integer arithmetic gave 1,895 distinct rational representatives for $Q=10,H=4$. Their reductions are pairwise distinct at $p=1{,}000{,}003$. For denominators $2,6,10$, the seven actual windows have 35 distinct entries and 140 distinct directed off-diagonal quotients. Every cross-window set of quotients has 25 values. At $p=10{,}007$ those seven windows still pass even though the larger universal certificate has a collision. For $Q=3,H=2$, among the 1,224 primes $12<p\le10{,}000$, 51 divide a nonzero determinant and the largest is 1,259.

The independent Lean 4.33.1 build compiled all 14 new modules with warnings as errors. Their objects matched the development build byte for byte. Exact-name kernel replay covered all 25 notebook modules in the closure. The audit checked 123 named declarations, including structure projections and constructors, and made 14 direct host and edge comparisons. Thirteen declarations are axiom-free. The remaining declarations use subsets of `propext`, `Classical.choice` and `Quot.sound`. From the pinned Lake environment, pass `Erdos478CanonicalRationalWindowImages` to the [notebook replay runner](../../../scripts/replay-research).
