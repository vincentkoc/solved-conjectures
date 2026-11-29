# Ordinary bases and efficient translate covers

Let \(\pi:G\twoheadrightarrow\mathbb Z/5\) be a homomorphism of finite abelian groups and \(K=\ker\pi\). Write the three consecutive allowed labels as \(0,1,2\). For every size budget \(k\), there exists an ordinary basis \(A+A=G\) of size at most \(k\) supported above those labels exactly when there are \(B,C\subseteq K\) such that
\[
 B+B=K,\qquad B+C=K,\qquad 2|B|+|C|\le k.
\]
Equivalently, the least size is \(\min_{B+B=K}(2|B|+\tau(B,K))\), where \(\tau(B,K)\) is the minimum number of translates of \(B\) covering \(K\). Bollobás, Janson and Riordan use this covering number and call \( |K|/(|B|\tau(B,K))\) the covering efficiency. [Exact finite budget](Green33FiveClassKernelBudget.lean) · [Bollobás, Janson and Riordan, *On covering by translates of a set*](https://arxiv.org/abs/0910.3815)

The quotient rows \(0\) and \(4\) force the fibers above \(0\) and \(2\) to be kernel bases after translation. The mixed rows at \(1\) and \(3\) force the middle fiber to complement each endpoint. Choose the smaller endpoint as \(B\). In the converse construction copy \(B\) to both endpoints and put \(C\) in the middle. Rows \(0,2,4\) use \(B+B\), while \(1,3\) use \(B+C\). Set-theoretic representatives suffice even for nonsplit extensions. Every consecutive triple can be brought to the displayed one by a translation in \(G\). [Forced mixed rows](Green33ForcedMixedQuotientRows.lean) · [Fiber assembly](Green33KernelFiberFamilies.lean) · [Earlier isolated-double result](DIAGONAL-KERNEL-BASES.md)

## A bound for every basis and every additive complement

Independently of the quotient construction, let \(B+B=K\) and \(B+C=K\) in any finite abelian group. Write \(b=|B|\), \(c=|C|\), \(n=|K|\), and \(E=bc-n\). Let \(R(s)\) count ordered representations \(s=b_1+b_2\) and \(H(y)\) count ordered representations \(y=b_1+c_1\). For every \(x\),
\[
 \sum_{u\in C}R(x-u)=\sum_{v\in B}H(x-v)\le b+E.
\]
The equality counts the same triples on both sides. The upper bound uses \(H(y)\ge1\) and \(\sum_y(H(y)-1)=E\). For any \(s\), choose \(x\) so that \(s\) occurs on the left. The other \(c-1\) terms are positive. Combining \(R(s)+c-1\le b+E\) with the reflection and energy bounds gives
\[
 c\le (b^2-2n)_+ + E+2,\qquad
 (b-1)(b-2)\le (b+E-c)(b^2+b-2n).
\]
In particular, an exact tiling \(B+C=K\) with \(bc=n\) and \(c\ge3\) requires \(b^2\ge2n+c-2\). [Translate-count identity](Green33MixedTranslateCounts.lean) · [Finite tradeoffs](Green33BasisComplementSurplus.lean) · [Reflection bound](Green33ReflectionRigidity.lean)

Suppose \(b\to\infty\), \((b^2-2n)/b\to d\), and \(E/b\to e\) for finite real \(d,e\). Dividing the product inequality by \(b^2\) gives
\[
 (\tfrac12+e)(1+d)\ge1.
\]
Indeed \(c/b=1/2+(E/b-(b^2-2n)/(2b))/b\to1/2\). Thus covering excess \(o(b)\) forces \(d\ge1\), and basis excess \(o(b)\) forces \(e\ge1/2\) under these limit hypotheses. The groups may vary along the family. [Second-order limit](Green33ComplementSecondOrder.lean)

## The finite and limiting cyclic coefficients

For a cyclic group of order \(5n\), the kernel is cyclic of order \(n\), including when \(5\mid n\). At every \(n\ge4\) a basis on the three labels satisfies the strict finite bound
\[
 2|A|^2>25n.
\]
For the weak inequality use \(2n\le b^2+2\), \(n\le bc\), integrality, and \(2b+c\le|A|\). Equality would force \(|A|=5t\) and \(n=2t^2\), then \(b=2t\) and \(c=t\). This gives an exact tiling with \(b^2=2n\), so the joint bound forces \(t\le2\). At \(t=2\), a kernel-checked exhaustive calculation excludes the size-\(4\) basis and size-\(2\) complement in \(\mathbb Z/8\). The strict bound for \(t\ge3\) also applies to the arbitrary abelian extensions above. An earlier notebook theorem already excludes \(b^2=2n\) for arbitrary kernel bases at all sufficiently large even cyclic orders. The budget reduction here treats every cofactor and arbitrary finite abelian kernels. [Earlier even-order bound](EVEN-ORDER-MIXED-SURPLUS.md) [Integral bounds](Green33FiveClassFiniteFloor.lean) · [Eight-element certificate](Green33EightComplementCertificate.lean) · [All cyclic cofactors](Green33FiveCyclicComplements.lean)

Attainment of the coefficient \(\sqrt{5/2}\) along unbounded cyclic orders \(5n\) is equivalent to the simultaneous existence, at arbitrarily large \(n\) and within every positive tolerance, of \(B+B=B+C=\mathbb Z/n\) with \(b/\sqrt n\) approaching \(\sqrt2\) and \(bc/n\) approaching \(1\). In the forward direction the exact budget gives both sets. Putting \(u=b/\sqrt n\) and \(v=c/\sqrt n\), the inequalities \(u^2\ge2-2/n\) and \(uv\ge1\) force \(u\) toward \(\sqrt2\) and \(v\) toward \(1/\sqrt2\) whenever \(2u+v\) approaches \(5/\sqrt2\) from above or below. In the reverse direction the same sets yield a supported basis, and the finite floor supplies the other side of the absolute error. The condition on \(B\) recovers the literal unrestricted Green 33 assertion. Whether it can hold together with the required efficiency remains open. [Finite stability](Green33FiveEndpointStability.lean) · [Coefficient equivalence](Green33FiveCoefficientEquivalence.lean) · [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

Direct enumeration at cyclic orders 5 through 30 in steps of five gave supported minima 3, 5, 6, 8, 8 and 10. Each agreed with the independent kernel-budget computation. A separate check of 157,445 basis/complement pairs at orders through 9 verified the mixed row cap and joint surplus, including 45 exact tilings. The focused replay target is **Green33FiveCoefficientEquivalence**. Lean 4.33.1 independently replayed fourteen modules and issued 48 named axiom reports, including eleven new modules with 31 reports. Nine other modules and their 35 reports matched a dependency-closed kernel receipt. Ten further reports accompanied comparison with the pinned Green 33 declaration. All used standard Lean axioms. Codex assisted with formalization and verification. [Replay](../README.md#replay)
