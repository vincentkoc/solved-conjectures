# Green 22. An explicit superexponential lower bound

For every integer $r\ge 2^{128}$, DeepMind’s literal finite-colouring threshold satisfies

$$N_0(r)\ \ge\ \exp\!\left(\frac{r\log r}{9600\log\log r}\right).$$

In particular, for every fixed $A>0$, eventually $N_0(r)\ge\exp(Ar)$. The proof formalizes Samuel Korsky’s published lower-bound construction with explicit constants. The upper-bound question in the pinned `Green22.green_22` asks for a witness smaller than the Green–Sawhney bound. The result here concerns the lower direction. [Korsky, Theorem 1.1 and §2](https://hexagonmath.org/pdf/2611.00978v1) · [Pinned formulation](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/22.lean) · [Green and Sawhney](https://arxiv.org/abs/2511.09365)

## Finite certificate

Let $B\ge1$ be integral, $E=100000(2B+1)^4+B+8$ and $X=2^E$. With $k$ further blocks, the colouring on the positive integers below $XB^k$ uses at most

$$2E + 25k\bigl(3+\lfloor\log_2(2\lfloor\log_2(2B)\rfloor)\rfloor\bigr)$$

colours. The integer logarithm follows Lean’s convention at zero. For each $N<XB^k$ and every palette of at least this size, `Green22IntervalCertificate.avoiding_colouring` gives a colouring of the pinned interval with no monochromatic sum-product pair. The proof permits equal inputs and covers both orders of $x,y\ge3$. In the initial interval it colours $n$ by $\lfloor\log_2(n^2)\rfloor$. In each later block it uses Korsky’s two-adic valuation bands. A complex phase is coloured by two coordinate bins, using at most 25 colours per band. Setting $B=2^{\lfloor\lfloor\log_2 r\rfloor/8\rfloor}$ and $k=\lfloor r/(2P)\rfloor$ with block palette $P$ gives the stated threshold for every eligible $r$.

## Simultaneous phases

Korsky invokes Turán’s simultaneous approximation of prime logarithms. Here `Green22QuantitativeCharacters.exists_multiplier_time` uses a finite mean-square argument. For any multiplicative $c$ of unit modulus on positive integers, there is one $0\le t\le 2^{100000(M+1)^4}$ such that $|c(y)e^{it\log y}-1|<1/32$ for every $1\le y\le M$.

For a polynomial $F(t)=\sum_{n\in S}c(n)e^{it\log n}$ with $1\le n\le R$ and $|c(n)|\le1$, the integral of $|F|^2$ on $[0,T]$ differs from $T\sum|c(n)|^2$ by at most $2R|S|^2$. Let $U$ and $S$ consist of the divisors of $(M!)^j$ and $(M!)^{j+1}$ with $j=32768M^2$. Both $U$ and $yU$ lie in $S$. The divisor-count product and Bernoulli’s inequality bound the lost fraction by $M/(j+1)$. Applying the integral estimate on the two complementary sets controls the error after multiplication by $c(y)e^{it\log y}$. Summing these errors and comparing with the full integral yields a common time. The factorial-power boxes resemble those used for a different averaging step in Korsky’s §3.

## The natural infimum

The finite forcing set has an infimum of type $\mathbb N$. To pass from the avoiding colouring to its minimum, `Green22KorskyLowerThreshold.threshold_lower` uses an explicit nonempty witness. The merged OMA Green–Sawhney proof already constructs one using `GreenSawhneyFinite.finite_color_bound`. The supplemental witness appends a short public consequence to that exact source, whose helper is private. The existing OMA upper-bound work and the original sources retain their respective credits. [Merged finite-forcing proof](https://github.com/lefttosolve2/open-math-agents/pull/12875) · [Korsky upper-bound formalization](https://github.com/lefttosolve2/open-math-agents/pull/137935) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1557) · [Left to Solve](https://www.lefttosolve.com/p/Green22.green_22)

## Replay

Use Lean 4.33.1 and formal-conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb`. Copy the 14 ordinary modules and the supplemental interval certificate and threshold into a single empty module root, giving both supplemental files their bare `.lean` names. To produce `Green22ForcingWitness.lean`, concatenate the bytes of the [merged OMA file](https://github.com/lefttosolve2/open-math-agents/blob/5d70f8804a33eb427aaf727fcaf16426b661dd81/proofs/Green22.green_22.variants.green_sawhney_bound.lean) and `Green22ForcingWitness.lean.in`, in that order. The original is Git blob `99d1236957e8323875b51c2269a52de2e733c87b`, SHA-256 `5b11b7fbea07ccc32f6cd1c6d064abd6e5608d0db7612cfe7c5b2977eb1c9b77`. The witness preserves every byte of the original proof.

All 17 modules were independently elaborated and kernel-replayed, including the generated witness. The 105 named declaration reports used only axioms among `propext`, `Classical.choice` and `Quot.sound`. The separate host comparison matched the canonical predicate, both input inequalities, the natural infimum, the original upper question and the lower-nine variant to the pinned source. The receipt covers 282 upstream source files and 1,410 object components. Replay digest `446688db6aba30b8958c97975bb49d40c47a62714b5627d5d1c74e13eb9ae695`.
