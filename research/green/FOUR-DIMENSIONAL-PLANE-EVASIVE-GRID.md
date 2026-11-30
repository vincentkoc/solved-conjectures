# Five coplanar points in the four-dimensional grid

For the one-based integer box $[N]^4$, let $f(4,N)$ be the maximum size of a set in which no five points lie on a real affine plane. For every odd prime $p\le N$, we obtain $f(4,N)\ge(p-1)^2$. For every $N\ge4$,

$$\lfloor N/2\rfloor^2\le f(4,N)\le4N^2.$$

Thus the fixed-dimension answer to the order question is $\Theta(N^2)$ at $d=4$. The exact maximum and the order in arbitrary dimension remain open. The declarations are **Green74QuinticAffineGrid.prime_grid**, **Green74FourDimensionalOrder.bounds** and **Green74FourDimensionalOrder.order**. [Pinned Green 74](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/74.lean), [original issue](https://github.com/google-deepmind/formal-conjectures/issues/1694).

## A projective family

Work in $F=\mathbb F_{p^5}$ and choose $t$ of degree five over $K=\mathbb F_p$. The three-dimensional space $E=\langle1,t,t^2\rangle$ contains the evaluations of all monic squarefree quadratics $P=(X-u)^2-v$, where $u\in K$ and $v\in K^\times$. For each $P$ choose $x\ne0$ with $x^2=cP(t)$ for some $c\in K^\times$. Such an $x$ exists because the projective multiplicative group $F^\times/K^\times$ has odd order. Monicity and the degree of $t$ give $p(p-1)$ distinct projective sites.

No three sites are collinear. If a third projective point in the span of $x,y$ has a square in $E$, expanding its square gives $xy\in E$. Write $x^2=P(t)$, $xy=Q(t)$ and $y^2=R(t)$, absorbing the nonzero scalars into the polynomials. Then $PR=Q^2$ is a polynomial identity because its degree is at most four. Squarefreeness of $P$ forces $Q$ proportional to $P$, hence $y$ proportional to $x$.

Suppose five sites lie in a projective plane. Three form a basis $x,y,z$ of its vector space $U$. Expand the squares of the two other sites modulo $E$. The two resulting independent equations in $xy,xz,yz$ leave at most one free direction modulo $E$. Their independence follows from the three-point exclusion. All products from $U$ therefore span at most four dimensions. In fact they span all five. If a nonzero linear functional $\ell$ killed all these products, the form $(u,v)\mapsto\ell(uv)$ would be nondegenerate on $F$ with a three-dimensional totally isotropic subspace in dimension five. This proves the projective exclusion.

## The real grid

Multiply the sites by a common nonzero scalar and take an affine chart. Averaging the first coordinate over the entire extension retains at least $(p-1)^2$ sites in some chart. Normalize the retained first coordinates to one. Map each of the four remaining coordinates to its standard integer representative plus one.

Real coplanarity of five lifts would force their integer differences to have real rank at most two. Reduction modulo $p$ cannot increase that rank. Homogenizing gives a vector space of dimension at most three containing the five projective sites. The upper bound follows by fixing two coordinates, which partitions the box into $N^2$ real planes each containing at most four chosen points. Bertrand's postulate supplies an odd prime between $\lfloor N/2\rfloor$ and $N$ for $N\ge4$.

## Scope and related work

Sudakov and Tomon discuss optimal-exponent subspace-evasive sets with an intersection allowance depending on the dimensions. Blache, Couvreur, Hallouin, Madore, Nardi, Rambaud and Randriam study finite-field quartic del Pezzo surfaces and their anticanonical codes. This proof uses multiplication in a quintic extension, removes the nonsquarefree labels and obtains the explicit plane allowance four. We make no priority claim for the underlying finite geometry. [Sudakov and Tomon](https://arxiv.org/abs/2207.13077), [Blache et al.](https://arxiv.org/abs/1903.09397).

The Open Math Agents reduction and its geometric step use a sphere layer, quadratic extension and norm graph for the large-dimension variant at $d=295$. Both arguments restrict quadratic equations to a plane. The result here determines the order at $d=4$ on the original integer and real predicates. [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/7701), [OMA geometric step](https://github.com/lefttosolve2/open-math-agents/pull/129527).

## Verification

Lean 4.33.1 independently rebuilt and kernel-replayed all 16 notebook modules. All 47 named axiom reports matched in development, replay and the exact host comparison. The only axioms used were `propext`, `Classical.choice` and `Quot.sound`. The comparison checked the original real embedding, five-element subset predicate, one-based extremal function and all-dimensional order statement at the pinned revision. The input inventory covered 282 pinned sources and 1,410 object components.
