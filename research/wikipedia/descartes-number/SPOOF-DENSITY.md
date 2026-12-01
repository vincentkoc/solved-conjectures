# Counting Descartes numbers and their ordinary factors

Let $H(X)=\sqrt{\log X\,\log\log X}$. For every real $c<1/2$ and every sufficiently large $X$, the number of **distinct Descartes numbers** up to $X$ is at most
$$
\sqrt X\,\exp(-cH(X)).
$$
Here a Descartes number is the original catalog product $mw$, with $w$ composite, $mw$ odd, $m,w$ coprime and $\sigma(m)(w+1)=2mw$. The estimate is unconditional. Whether $198585576189$ is the only such number remains open. [Original count and exact conjecture comparison](DescartesOriginalDensity.lean) · [Pinned catalog statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/DescartesNumber.lean)

László Tóth counts odd ordinary factors $m$ for which $2m/\sigma(m)-1=1/w$ for some positive integer $w$, including even $w$. For every $c<1/\sqrt2$ the number of these factors through $X$ is at most $X\exp(-cH(X))$ eventually. Their natural and Schnirelmann densities are both zero. These are Conjectures 2 and 3 in the published paper, numbered 3 and 4 in the arXiv version. Tóth's proposed asymptotic $\pi_S(X)\sim10\log X$ remains open. [Exact rational test, count and densities](DescartesTothFactors.lean) · [Tóth, CMST 27 (2021), §§II–III](https://doi.org/10.12921/cmst.2021.0000005) · [arXiv version](https://arxiv.org/abs/2101.09718)

Davenport's continuous limiting distribution of $m/\sigma(m)$ already implies qualitative density zero. The permitted values lie in the closed countable set consisting of $1/2$ and $1/2+1/(2w)$ for positive $w$. This set has zero mass under an atomless limit. The quantitative proof below uses finite divisor counts and Rankin's method. [Jennings, Pollack and Thompson on Davenport's theorem](https://arxiv.org/abs/1306.0537)

## A divisor determines the large prime

Write $d=2m-\sigma(m)$. The factor equation gives $d>0$, $dw=\sigma(m)$ and $d(w+1)=2m$. In $m=up$ with $p$ prime and $p\nmid u$, either $p\mid\sigma(u)$ or $d\mid 2u$ and
$$
(2u-\sigma(u))p=d+\sigma(u).
$$
The coefficient is positive, so the divisor $d$ determines $p$ at fixed $u$. For $m=(up)^2$ put $t=\sigma(u^2)$. Either $p\mid t$ or $d\mid 2u^2$ and $(2u^2-t)p^2=t(p+1)+d$. The latter equation has at most one positive solution for fixed $u,d$. [Linear certificate](DescartesSpoofDivisorCode.lean) · [Quadratic certificate and injectivity](DescartesSquarePrimeCode.lean)

For both exponents $e=1,2$ the number of possible primes for a cofactor $u$ is at most $\omega(\sigma(u^e))+\tau((2u)^2)$. The first term times $\log 2$ is at most $2e\log u$. For the second, every $d\mid v^2$ admits a representation $d=t^2k$, $v=tkh$. Counting the triples with $tkh\le B$ gives
$$
\sum_{v\le B}\tau(v^2)\le B(1+\log B)^2.
$$
[Prime counts](DescartesCofactorFiber.lean) · [Square divisors](DescartesSquareDivisorBudget.lean) · [Summation over cofactors](DescartesCofactorTotals.lean)

Let $R_e(X)$ count $1\le a\le X$ for which the equation has a positive solution at $m=a^e$. For $1\le Y\le X$ and $\log X\ge1$ the finite bound is
$$
R_e(X)\le \Psi(X,Y)+27\frac{X}{Y}(\log X)^2,
$$
where $\Psi(X,Y)$ counts positive integers through $X$ with all prime factors at most $Y$. A prime $p>Y$ either occurs at least twice in $a$, costing at most $X/Y$ by summing reciprocals of squares, or gives an exactly-once cofactor $u\le X/Y$. Choosing $Y$ near $\tfrac12\exp(bH(X))$ for $c<b<1/\sqrt2$ and using the notebook's tilted Euler-product bound yields the stated exponent. [Finite split](DescartesSpoofPopulation.lean) · [Finite cost](DescartesRoughCost.lean) · [Optimized smooth count](DescartesOptimizedSmooth.lean) · [Cutoff estimates](DescartesScaleAbsorption.lean) · [Joint bound for both exponents](DescartesOptimizedDensity.lean)

For an original Descartes number, $mw$ and $w$ are odd. The factor equation forces $\sigma(m)$ odd, hence $m=a^2$ by the odd-square criterion. The positive deficit gives $w=\sigma(m)/d$. Thus each product is determined by a root $a\le\lfloor\sqrt X\rfloor$. The scale at the integer square root is eventually at least $rH(X)$ for every $0<r<1/\sqrt2$, giving the coefficient $1/2$ in the original count. The contributor ppleskov proved the square-core step in OMA’s reduction of the uniqueness question. [Original factor transfer](DescartesOriginalRoots.lean) · [Integer-root scale](DescartesSquareRootScale.lean) · [OMA square-core step](https://github.com/lefttosolve2/open-math-agents/pull/20365)

From the pinned Formal Conjectures Lake environment run `lake env python3 "$runner" DescartesOriginalDensity DescartesTothFactors`, with `runner` set to the notebook replay script. Independent replay rebuilt four catalog modules, eleven signed notebook dependencies and fourteen proof modules. All 49 named axiom reports use only standard axioms. A separate comparison checked the literal upstream type, both count normalizations and declaration ownership against the compiled environments.
