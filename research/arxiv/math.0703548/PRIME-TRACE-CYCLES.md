# Frobenius cycles for the Hattori–Stallings trace

Let $R$ be a commutative ring of prime characteristic $p$, let $A$ be a finite idempotent matrix over $R[G]$, and write $v([g])$ for its Hattori–Stallings trace at the conjugacy class of $g$. If $v([g])\ne0$, there is an integer $d$ with
$$
1\le d\le |\operatorname{supp} v|,\qquad
g^{p^d}\sim g,\qquad v([g])^{p^d}=v([g]).
$$
The same period controls the conjugacy class and the original coefficient. In particular the coefficient vanishes if some homomorphism sends $g$ to an element of finite order divisible by $p$. The target group of that homomorphism can be infinite. [Trace cycle and vanishing theorems](BassTracePrimeObstruction.lean)

For a domain of characteristic $p$, this proves the pinned Bass assertion for every torsion group and every group whose nonidentity elements are detected in finite $p$-group quotients. More generally, the detecting groups can be infinite provided every element has $p$-power order. For a general group the exact remaining statement is vanishing on infinite-order elements satisfying the two simultaneous cycle conditions above. [Catalog equivalence and group cases](BassTracePrimeCatalog.lean) · [Pinned Bass conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/math.0703548/FarrellJonesConsequences.lean)

## Trace and support

For the group algebra of a field of characteristic $p$, the class trace of $x^p$ is the sum of the $p$th powers of the class traces over the fibers of $[g]\mapsto[g^p]$. Farkas and Linnell recall this classical identity in *Trivial Units in Group Rings*. Here a polynomial derivative proves the mixed coefficients vanish for every additive cyclic trace with target of characteristic $p$. Applying this calculation to matrix units yields the Frobenius identity for the whole matrix class trace over a commutative ring. [Farkas–Linnell](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/trivial-units-in-group-rings/462D9347718D92003B329306A11AB766) · [Cyclic derivative](BassTraceCyclicDerivative.lean) · [Additivity under the trace](BassTraceAdditivePower.lean) · [Matrix identity](BassTraceIdempotentFrobenius.lean)

Idempotence makes the trace vector fixed by that identity. Every class in its finite support has a predecessor in the support. The power map therefore permutes the support, and along a cycle its coefficient advances by Frobenius. In any group image a finite order divisible by $p$ strictly decreases on taking the $p^d$th power, which excludes conjugacy there. [Catalog trace coordinate](BassTraceClassVector.lean) · [Frobenius transport](BassTraceFrobeniusTransport.lean) · [Finite cycles](BassTraceFiniteCycles.lean)

Bartels, Lück and Reich formulate the integral-domain target as Conjecture 0.6 and give a Farrell–Jones criterion in Theorem 0.7. For integral group rings, Linnell’s conjugacy restriction and Berrick–Hesselholt’s Theorem A give an all-powers antecedent. The positive-characteristic result here uses only the power $p$ and bounds the common period from the actual idempotent. The 2026 proof for complex group rings treats coefficients in $\mathbb C$. The unrestricted integral-domain assertion remains open in the pinned catalog. [Bartels–Lück–Reich](https://arxiv.org/abs/math/0703548) · [Berrick–Hesselholt](https://arxiv.org/abs/1305.6438) · [Complex group rings](https://github.com/openai/math/blob/main/preprints/The-Bass-trace-conjecture-for-complex-group-rings-September-24-2026/build/sections/01-introduction.tex) · [Catalog status](https://lefttosolve.com/p/Arxiv.math.0703548.bass_conjecture_integral_domain)

## Replay

From the pinned Formal Conjectures Lake environment, run the notebook’s `scripts/replay-research` with `BassTracePrimeCatalog`. The independent Lean 4.33.1 replay rebuilt eight notebook modules and the canonical source. It checked 26 embedded axiom reports. A separate source comparison checked 31 named declarations, including the definitions used to identify the actual catalog trace with a coordinate of the finite vector. The catalog statements use `type_of%` on the pinned declaration. The reports used only propositional extensionality, classical choice and quotient soundness.
