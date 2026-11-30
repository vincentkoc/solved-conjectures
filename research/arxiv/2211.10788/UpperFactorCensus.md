# Numbers and multiplicities of the upper index factors

For \(U_j=2F_j+F_{j+2}\), the homogeneous index form \(H_{r,d}\) takes the value \(U_{r+d(n+1)}\) at \((F_n,F_{n+1})\). Put \(P_{r,d}(X)=H_{r,d}(X,1)\). The earlier spectrum theorem lists the degrees occurring in \(P_{r,d}\bmod p\). For every offset \(r\ge0\), step \(d>0\) and ordinary prime \(p\ne5,11\), the following formula gives the number \(c_n\) of distinct monic irreducible factors of each degree \(n>0\). Each such factor occurs with multiplicity \(p^{v_p(d)}\). [Earlier spectrum](CompositeStepFactorSpectrum.md) · [Möbius formula](HosoyaUpperMobiusFactorCounts.lean) · [Factor exponent](HosoyaIndexFactorMultiplicity.lean)

Work in \(\mathbb F_p[\omega]/(\omega^2-\omega-1)\) and write \(u=(3+\omega)\omega^r\). Let \([v]_1\) denote the coefficient of \(\omega\). For \(j>0\), set \(M_j=p^j+1\) if \(j\) is odd and \(p\bmod5\in\{2,3\}\), and \(M_j=p^j-1\) otherwise. With \(g_j=\gcd(M_j,d)\), put
\[
R_j=g_j\,\mathbf1_{[u^{M_j/g_j}]_1=0}-\mathbf1_{[u]_1=0}.
\]
Then \(R_j\) counts the distinct affine roots defined over \(\mathbb F_{p^j}\), and
\[
 c_n=\frac1n\sum_{ij=n}\mu(i) R_j .
\]
For example, \(p=7,r=0,d=12\) gives four linear and four quadratic factors. For \(p=3,r=3,d=12\) the reduction has degree nine and consists of three linear factors each of multiplicity three. [Extension test](HosoyaIndexExtensionCounts.lean) · [Divisor-sum identity](HosoyaUpperFactorCensus.lean)

At conjugate roots \(a,b\) of \(T^2-T-1\) the evaluations of \(u\) are \(A=(3+a)a^r\) and \(B=(3+b)b^r\), both nonzero. The coordinate \(w=(x+a)/(x+b)\) takes the affine roots to \(w^d=B/A\), with \(w=1\) omitted at infinity. The condition that \(x\) is fixed by the \(j\)th Frobenius is \(w^{M_j}=1\). The cyclic group of \(M_j\)th roots of unity contributes either \(g_j\) solutions or none. Factoring the \(p\)-part out of the power equation leaves a separable difference of powers, since the two linear forms have distinct zeros. Descent through each separable irreducible factor gives its exponent over the base field. [Power fibres](HosoyaExtensionRootFibres.lean) · [Frobenius count](HosoyaIndexFrobeniusCensus.lean) · [Geometric multiplicities](HosoyaModularIndexRamification.lean)

At 11, the polynomial is \(4^r(X+4)^d\). At 5, it is \((X+3)^{d-1}(U_r(X+3)+d3^r)\). In particular the reduction is the zero polynomial exactly when \(5\mid d\) and \(5\mid U_r\). These are polynomial identities in every degree. They include degree drops and repeated factors. [Exceptional characteristics](HosoyaRamifiedIndexPolynomial.lean)

The canonical DeepMind question asks whether infinitely many distinct values \(U_j\) are prime. The result here classifies the finite-field factorizations of the associated index polynomials. Infinitude of prime values remains open. Brochero Martínez, Reis and Silva treat factor counts for compositions over finite fields. [Pinned definition and question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788) · [Finite-field antecedent](https://arxiv.org/abs/1901.02951) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Existing statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156)

Independent polynomial arithmetic checked 1,944 reductions and 18,468 extension counts, including 162 degree drops and 228 steps divisible by the characteristic. On Lean 4.33.1 the independent kernel replay checked 24 modules and 36 named declarations. Two of the 111 axiom reports were axiom-free. All others used only `propext`, `Classical.choice` and `Quot.sound`. All 282 recursively resolved Formal Conjectures sources matched the pin. The comparison checked the canonical infinite set, the index-form specialization at consecutive Fibonacci numbers and the count of distinct normalized factors of each degree.

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaUpperMobiusFactorCounts HosoyaIndexFactorMultiplicity HosoyaRamifiedIndexPolynomial)
~~~

Codex assisted with the formalization.
