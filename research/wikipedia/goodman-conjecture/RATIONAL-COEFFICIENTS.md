# Goodman's bound for rational germs

Let $p\ge1$ and $n>p$. Suppose $f$ agrees near zero with $P/Q$, where both polynomials have degree at most $p$ and $Q$ has no zero in the open unit disk. For the catalog’s Taylor coefficients $b_j=f^{(j)}(0)/j!$ and Goodman weights $G_{p,n,k}$, the following inequalities hold.
$$
 |b_n|\le\sum_{k=1}^p W_{p,n,k}|b_k|,\qquad
 n|b_n|\le\sum_{k=1}^p k G_{p,n,k}|b_k|
        \le p\,\mathrm{goodmanBound}(f,p,n),
$$
Here
$$
 W_{p,n,k}=\frac{(n-1)!}{(n-p-1)!(k-1)!(p-k)!(n-k)}.
$$
The first bound uses only the rational germ. The declaration `GoodmanConjecture.RationalCoefficients.original_for_rational` retains the original normalized $p$-valency hypotheses and proves its stated inequality under the extra disk-regular rational representation. [Rational coefficient bounds](GoodmanDiskQuotientBound.lean) · [Original declaration and definitions](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/GoodmanConjecture.lean)

The weight of $|b_p|$ in the interpolation bound is sharp in the original valency class. For $f(z)=(z/(1-z))^p$, the first $p-1$ positive-index coefficients vanish, $b_p=1$ and $b_n=\binom{n-1}{p-1}=W_{p,n,p}$. The disk map $z\mapsto z/(1-z)$ is injective. Each fiber of its $p$th power has at most $p$ points, and the preimages of $(1/4)^p$ realize a fiber of size exactly $p$. This verifies the catalog’s valency condition while giving the exact growth exponent $p-1$ for fixed $p$. [Valency witness](GoodmanExtremalValence.lean) · [Coefficients and sharpness](GoodmanSharpLastCoefficient.lean)

Factor $Q/Q(0)$ into terms $1-u z$ with $|u|\le1$, adding $u=0$ factors up to order $p$. Multiplication by $z$ shifts Taylor coefficients, so the shifted sequence $(b_{j+1})_{j\ge0}$ satisfies the corresponding constant-coefficient recurrence. Interpolate alternating signed magnitudes of its first $p$ terms at the integer nodes. Induction using a recurrence factor and forward differences bounds all later terms by the extrapolated polynomial. The absolute Lagrange coefficients give $W_{p,n,k}$. Direct factorial comparison gives $nW_{p,n,k}\le k G_{p,n,k}$. [Taylor shifts](GoodmanRationalTaylor.lean) · [Recurrence](GoodmanQuotientRecurrence.lean) · [Extrapolation](GoodmanContractiveExtrapolation.lean) · [Interpolation](GoodmanRationalLagrange.lean) · [Weights](GoodmanRationalWeights.lean) · [Comparison](GoodmanRationalComparison.lean)

The rational coefficient estimates belong to the classical theory of Turán inequalities and Taylor domination. De Bruijn treats Makai’s sharp bound for power sums, and Batenkov and Yomdin give the rational generating-function connection. On the formal catalog, the OMA reduction isolates $p=1$ and the remaining $p\ge2$ case. Its univalent endpoint has a separate de Branges proof. The general question for normalized $p$-valent functions with $p\ge2$ remains open. [De Bruijn](https://doi.org/10.1007/BF02020939) · [Batenkov and Yomdin](https://arxiv.org/abs/1301.6033) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/35157) · [Univalent endpoint](https://github.com/lefttosolve2/open-math-agents/pull/68800) · [Left to Solve](https://lefttosolve.com/p/GoodmanConjecture.goodman_conjecture)

From the pinned Lake environment run `lake env python3 "$runner" GoodmanDiskQuotientBound GoodmanSharpLastCoefficient`, where `runner` points to the [notebook replay script](../../../scripts/replay-research). An independent Lean 4.33.1 replay rebuilt and kernel-checked the pinned catalog module and nine notebook modules. All 24 named axiom reports used only `propext`, `Classical.choice` and `Quot.sound`.
