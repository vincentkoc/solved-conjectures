# How many labels must lie outside two reflected Ruzsa graphs?

Let a prime `p` grow and put `q=p(p-1)`. Suppose finite sets `A` in the cyclic group of order `q` cover a fraction tending to one by ordinary sums, and `|A|/√q → √2`. For every choice of a translated Ruzsa graph and its reflected translate, their union `C` satisfies

```text
liminf |A ∖ C|/p ≥ √2 − (1 + √97)/8 = 0.0581063…
```

The reflection center, common translate and cyclic coordinates may all change with the prime. Every sufficiently large member of such a sequence has more than `p/18` labels outside the two graphs. [Limiting theorem `critical_outsiders`](Green33RuzsaCriticalOutsiders.lean)

There is also a sharp characterization when `|A ∖ C| = o(p)`. The sumset covers density one exactly when `|C ∖ A| = o(p)`. Such sets satisfy `|A|/√q → 2`, and taking `A = C` attains this coefficient for density-one coverage. [Equivalence and size limit](Green33RuzsaRigidity.lean) · [Size and coverage of the full union](Green33RuzsaFullCarrier.lean)

## Finite statement and the pinned question

Use any additive isomorphism from `ℤ/qℤ` to `𝔽ₚˣ × 𝔽ₚ`, with multiplication in the first coordinate. In those coordinates write `B = {(x,x) : x ≠ 0}`. The set `C` is a common translate of `B ∪ (t−B)`. The proof constructs the isomorphism by the Chinese remainder theorem and cyclicity of the multiplicative group. Write `n = |A|`, `u = |A ∖ C|` and `h = q − |A+A|`. For every prime `p ≥ 256`,

```text
(2p + u)p + 4u² ≤ (n + 10)p + 8h + 8un + 4u + 2p(160⌊√p⌋ + 17).
```

Thus `p ≥ 2³²`, `70n ≤ 99p` and `2048h ≤ p²` imply `18u > p`. In particular the literal pinned hypotheses `A+A = univ` and `|n/√q − √2| < 99/70 − √2` imply this conclusion at these orders. Green 33 quantifies over all positive tolerances and asks for arbitrarily large cyclic orders. This theorem constrains the placement of labels on one sequence of orders. Existence at the proposed size remains open. [Finite inequality and cyclic coordinates](Green33RuzsaCyclicCarrier.lean) · [Finite corollaries](Green33RuzsaCriticalOutsiders.lean) · [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49)

## Counting sums lost to a deletion

Take `t=(w,v)` with `w ≠ 0`. A point of the graph with parameter `x` and a reflected point with parameter `y` sum to `(wx/y,v+x−y)`. When `x ≠ y`, the ratio and difference determine both parameters. Thus distinct off-diagonal mixed pairs give distinct targets. A target whose two pure quadratic discriminants are nonsquares cannot be recovered by two points on either graph. Along row `x`, test the quadratic character on

```text
P(y) = y [y(v+x−y)² − 4wx],
Q(y) = (v−x+y)² − 4wy/x.
```

All but at most three nonzero rows satisfy `x ≠ v` and `x²−vx+w ≠ 0`. On each such row the number `mₓ` of off-diagonal parameters for which both tests are negative satisfies `|4mₓ−p| ≤ 160⌊√p⌋+17`. The quartic `P` and the sextic `PQ` each have a simple root at zero. The notebook’s elementary Stepanov estimate bounds both character sums. Completing the square gives the exact complete sum `−1` for `Q`. [Character tests](Green33RuzsaRowCharacters.lean) · [Sextic estimate](Green33RuzsaSexticBound.lean) · [Conic count](Green33RuzsaQuadraticSum.lean) · [Row counts](Green33RuzsaRowCounts.lean) · [Earlier Stepanov proof](GREEN-35-PARABOLA-SIGNS.md)

After deleting a graph point, every target counted in its row is either missing from `A+A` or uses a label in `U = A ∖ C`. The bound `2|U+A| ≤ 2un − u² + u` counts each unordered pair of outside labels once and includes the diagonal. Apply this on both sides of the reflection and use `|B ∩ (t−B)| ≤ 2`. This gives the finite inequality. In the other direction, distinct off-diagonal mixed pairs leave at most `2(p−1)` holes for the full union, and each deleted point can cost at most `2(p−1)` additional sums. [Unique representations](Green33RuzsaMixedSums.lean) · [Deleted rows](Green33RuzsaDeletedRows.lean) · [Overlap](Green33RuzsaCarrierCounts.lean) · [Reflection](Green33RuzsaCarrierReflection.lean) · [Outside pairs and finite bound](Green33RuzsaFiniteRigidity.lean)

When `h/q → 0` and `n/√q → a`, dividing by `p²` and passing to a subsequence realizing `z = liminf u/p` gives `2+z+4z² ≤ a+8az`. At `a=√2`, the smaller root of this quadratic is the stated constant. Its optimality among unrestricted sets is open. [General limiting tradeoff](Green33RuzsaLimitingTradeoff.lean)

## Sources and verification

The graph is Ruzsa’s cyclic Sidon construction. Martin and O’Bryant give it in §2.2.1, and Cilleruelo develops related finite-field incidence estimates. The notebook’s earlier one-eighth deficit places the graph and its reflection in separate parity layers in the cyclic group of order `2q`. Here both lie at order `q`, where their full union already covers density one. [Martin and O’Bryant](https://arxiv.org/pdf/math/0408081) · [Cilleruelo](https://arxiv.org/abs/1003.3576) · [Caicedo, Gómez, Gómez and Trujillo](https://arxiv.org/abs/1411.5741) · [Doubled-order calculation](REFLECTED-SIDON-LAYERS.md)

The 14 modules print 34 axiom reports. Replay the root `Green33RuzsaRigidity` with the notebook runner in the pinned Lean 4.33.1 environment. The independent replay covers 17 notebook modules. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. Codex assisted with the proof and formalization. [Replay instructions](../README.md#replay)
