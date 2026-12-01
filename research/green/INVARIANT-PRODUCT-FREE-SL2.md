# Invariant product-free sets in the special linear group of degree two

For every prime $p≥7$, the largest size of a conjugation-invariant product-free subset of $G=\mathrm{SL}_2(\mathbb F_p)$ is

| Prime | Largest size | All attaining sets |
| --- | ---: | --- |
| $p≡1\pmod 4$ | $1$ | $\{-I\}$ |
| $p≡3\pmod 4$ | $(p^2+1)/2$ | $\{-I\}$ together with either of the two negative unipotent classes |

**Every unrestricted maximizer breaks conjugation symmetry.** Fix distinct points on the projective line and take the set of matrices sending the first to the second. It is product-free and has $p(p-1)$ elements, strictly more than the invariant maximum. The exact unrestricted maximum in Green 5 remains open. The Lean theorem `Green5InvariantExtremizers.symmetry_breaking` uses the original `MaximalFor IsProductFree Set.ncard` hypothesis. [Pinned Green 5](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/5.lean) · [Classification and comparison](Green5InvariantExtremizers.lean) · [Projective transporter](Green5ProjectivePointCoset.lean)

## Trace and conjugacy

Kishnani, Kundu and Mishra describe the products of conjugacy classes in $\mathrm{SL}_2$ and its projective quotient over fields of $u$-invariant at most two. Their results include the class products underlying this classification. Garion treats conjugacy-class expansion in the finite projective groups. The Lean argument below proves just the matrix identities and finite-field facts used in the extremal comparison. The coset lower bound is the elementary point-stabilizer construction discussed by Kedlaya. [Kishnani, Kundu and Mishra](https://arxiv.org/abs/2305.09886) · [Garion](https://arxiv.org/abs/1307.6662) · [Kedlaya](https://arxiv.org/abs/0708.2295)

For trace $t$ with $t^2≠4$, the determinant $\det(v,gv)$ is a nondegenerate binary quadratic form. It represents $1$ over the odd prime field, so $(v,gv)$ conjugates the companion matrix of trace $t$ to $g$ in $G$. Another binary quadratic calculation gives $h$ such that the companion matrix, $h$, and their product all have trace $t$. An invariant product-free set must therefore avoid the entire class. The positive unipotent classes are excluded by the upper shears with entries $9t,16t,25t$, using $3^2+4^2=5^2$. [Quadratic values](Green5FiniteQuadraticValues.lean) · [Regular trace classes](Green5RegularTraceClasses.lean) · [Products excluding classes](Green5UnipotentExclusions.lean)

Write a negative unipotent as
\[
P_t(x,y)=
\begin{pmatrix}-1-txy & tx^2\\-ty^2 & -1+txy\end{pmatrix}.
\]
At fixed nonzero $t$, nonzero vectors give one conjugacy class. The zero vector supplies $-I$. Two vectors give the same matrix exactly when they agree up to sign, so the whole family has $(p^2+1)/2$ elements. The square of the class of $t$ meets the class of $-t$. Thus both cannot occur in an invariant product-free set. When $-1$ is a square, they coincide. [Orbit parametrization](Green5UnipotentOrbits.lean) · [Two-element fibres](Green5NegativeOrbitCardinality.lean)

If $P_t(v)P_t(w)=P_t(u)$, taking traces gives $t^2\det(v,w)^2=4$. Evaluating $\det(v,P_t(u)v)$ on both sides gives $\det(v,u)^2=-\det(v,w)^2$. The latter determinant on the right is nonzero, so such a product forces $-1$ to be a square. When $p≡3\pmod 4$, both negative families are therefore product-free, and their opposite square classes distinguish them. [Product obstruction](Green5NegativeOrbitProduct.lean) · [All invariant sets](Green5InvariantProductFreeClassification.lean)

## Verification

Run the notebook’s `scripts/replay-research` on `Green5InvariantExtremizers` in the pinned Lake environment. Lean 4.33.1 independently rebuilt ten modules. All 71 named axiom reports agreed across development objects, independent objects and the original host comparison. Each used only axioms among `propext`, `Classical.choice` and `Quot.sound`. The source and object inventory covered 282 pinned upstream files and 1,410 object components. A separate finite enumeration checked all conjugacy-class products needed for the invariant extrema at the eight primes from 7 through 31.
