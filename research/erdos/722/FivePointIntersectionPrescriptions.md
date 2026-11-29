# Prescribing intersections of five-point Steiner systems

For every integer $d\ge2$, put $v=16^d+1$ and $b=\binom v3/10$. There is an $S(3,17,v)$ with carrier blocks $A$ and a nonempty family $F$ of labelled $S(3,5,v)$ systems on the same points. Every $H\in F$ has $b$ blocks and admits both prescriptions below inside the same family. [Lean theorem](Erdos722FivePointIntersectionFamily.lean)

- For every integer $0\le j\le b-84$, some $K\in F$ shares exactly $j$ blocks with $H$.
- Choose any $S\subseteq H$ with at most one block wholly inside each carrier in $A$. Some $K\in F$ has $H\cap K=S$. The chosen blocks may meet on points in different carriers.

At $d=2$ there are 257 points, 4,112 carriers and 279,616 five-point blocks in each refinement. The interval runs from zero through 279,532. The theorem gives a guaranteed interval. Values above it include $b$ itself. The exact set of attainable sizes above the cutoff remains open in this construction.

## The local system

On the points modulo 17, take all translates of
$$
\{0,1,2,6,13\},\quad \{0,1,3,9,15\},\quad
\{0,1,4,7,8\},\quad \{0,2,4,9,12\}.
$$
The four starters were selected by exact cover of the 40 translation orbits of triples. Their translates have 68 distinct columns. Every three point rows share exactly one column and every column contains five points. Lean checks the incidence masks. Separate permutation certificates attain every local intersection size from zero through 14, as well as 23, 24, 38 and 68. [Incidence certificate](Erdos722FiveIntersectionSeed.lean) · [Permutation certificates](Erdos722FiveIntersectionPermutations.lean)

For each of the four starters a permutation fixes its five points and maps every other block away from the reference system. The proof transports these four certificates by translation. Thus every designated block has a pointwise-fixing permutation with that block as the entire intersection. [Pointed construction](Erdos722PointedFiveBlockPermutations.lean)

## Independent choices on carriers

Use the projective subline construction over the field of order 16 for the carrier system. Inside each carrier, label a copy of the 17-point pattern independently. A triple determines one carrier and then exactly one five-point block. Distinct carriers share at most two points, so each five-point block has a unique carrier. The global intersection counts therefore add. For an arbitrary reference labelling $u$, compose every local permutation with the existing labelling at its own carrier. This realizes the same choices from every member of $F$. [Subline construction](../Erdos722ProjectiveSublines.lean) · [Relative intersections](Erdos722RelativeRefinementIntersections.lean)

Three carriers already realize every total from zero through 120. Three counts from $[0,14]$ give $[0,42]$. Adding 38 to two small counts gives $[38,66]$. The remaining intervals come from $38+24+[0,14]$, $68+[0,14]+[0,14]$, $68+23+[0,14]$ and $68+38+[0,14]$. For $m\ge3$, the intervals obtained by adding zero or 68 to $[0,68m-84]$ overlap, giving $[0,68(m+1)-84]$. For a prescribed set of blocks use a disjoint copy on each empty carrier and a pointed copy on each occupied carrier. [Allocation lemma](Erdos722FiveBlockSumInterval.lean) · [Prescribing the set itself](Erdos722ThinRefinementIntersections.lean)

## Relation to earlier results

Yan and Zhou proved that orthogonal pairs exist at $4^e+1$ for every even $e\ge2$. This includes disjoint pairs at every order here. Ebert studied prescribed common blocks for inversive planes, whose parameters at block size five give 17 points. Kramer and Mesner determined intersection sets for four other small Steiner systems. The present construction supplies the full interval and the carrier-wise prescribed set of blocks from every member of one family. The notebook's earlier critical-size prescription concerns $k=2t$ and partial point labellings. [Yan and Zhou](https://doi.org/10.1016/j.jcta.2023.105782) · [Ebert](https://doi.org/10.1016/0012-365X%2894%2990374-3) · [Kramer and Mesner](https://doi.org/10.1016/0097-3165%2874%2990054-5) · [Critical-size prescription](CriticalPrescribedSteinerIntersections.md)

The pinned Erdős 722 declaration asks for a design at all sufficiently large admissible orders for each $1\le r<k$. Keevash proved that existence theorem. The family here has $r=3$, $k=5$ and the specified orders $16^d+1$. Both intersection prescriptions add conditions beyond existence. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665)

The live duplicate check found three completed Erdős 722 substeps in the Left to Solve solved catalogue. DeepMind’s related work includes the canonical block-design definition and an asymptotic packing and covering statement. The tracker searches returned no matching family with these two prescriptions. [DeepMind definitions](https://github.com/google-deepmind/formal-conjectures/pull/5495) · [Asymptotic packings](https://github.com/google-deepmind/formal-conjectures/pull/4248) · [Open Math Agents reduction](https://github.com/lefttosolve2/open-math-agents/pull/17505) · [Left to Solve](https://lefttosolve.com/p/Erdos722.erdos_722)

Lean 4.33.1 independently rebuilt and kernel-replayed all fifteen notebook modules. The seven new objects agreed byte for byte with development. Six typed checks compared the quantifiers and the 257-point specialization with the pinned predicates. Across fifteen new declarations and four earlier inputs, the axiom audit found only `propext`, `Classical.choice` and `Quot.sound`. The pinned host theorem carries its existing `sorryAx`. Independent enumeration verified the 680 triples, nineteen local counts and all 68 pointwise-fixing singleton intersections.

From the pinned Formal Conjectures Lake environment, set `runner` to the notebook's `scripts/replay-research` and run

```bash
lake env python3 "$runner" Erdos722FivePointIntersectionFamily
```
