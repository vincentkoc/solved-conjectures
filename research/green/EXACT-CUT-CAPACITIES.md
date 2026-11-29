# Exact cut capacities for four binary relations

Let $D$ be a finite set of directions in a binary vector space with $|D|-\operatorname{rank}(D)\le4$. Suppose its shortest odd zero-sum subset has size $g\ge3$. A cut is a binary labelling of the vertices. It misses an edge when the endpoints have the same label. For every nonnegative integer $b$, define
$$
K(g,b)=bg-2\left\lceil\frac{b\lfloor g/3\rfloor}{3}\right\rceil .
$$
Every such $D$ admits $K(g,b)$ linear cuts missing each direction at most $b$ times. For each odd $g\ge3$ there is one direction set of nullity exactly four on which an arbitrary family of $k$ cuts satisfies that budget if and only if $k\le K(g,b)$. The same example works for every $b$. [Linear cuts](capacities/Green51CutBudgetRounding.lean) · [Exact worst case](capacities/Green51ExactCutCapacities.lean)

| Odd girth $g$ | $K(g,1)$ | $K(g,2)$ | $K(g,3)$ | Worst fractional cut-covering number |
|---|---:|---:|---:|---:|
| 3 | 1 | 4 | 7 | 7/4 |
| 5 | 3 | 8 | 13 | 13/10 |
| 7 | 5 | 10 | 17 | 17/14 |
| 9 | 7 | 14 | 21 | 7/6 |

At $b=1$, the extremal family maps into the even-dimensional projective cube of width $2k+1$ exactly when $2k+1\le K(g,1)$. This gives equality in the preceding projective-width bound at every odd girth. At $b=3$, write $L=3g-2\lfloor g/3\rfloor$. Then $L$ cuts suffice to cover each edge at least $L-3$ times. On the extremal family every cover by $n$ cuts with at most $b$ misses satisfies $3n\le Lb$. The largest possible value of Šámal’s fractional cut-covering number in this class is therefore $L/(L-3)$. Green 51 in its unrestricted form remains open. [Projective targets](capacities/Green51AllGirthTargets.lean) · [Exact fractional bound](capacities/Green51CutCoverRatios.lean) · [Šámal, Observation 1.1](https://dmtcs.episciences.org/articles/2134/download)

## Constructing the cuts

Give each direction $b$ slots. Apply the preceding proof’s column reductions to the original multiplicities, then lift each reduction to all $b$ copies. At a terminal seven-plane profile of multiplicity $t$, the Fano line packing supplies $3bt-2\lceil bt/3\rceil$ bins. Both parities of $b$ work because the extra columns can be absorbed into one bin whenever the row parities match. Collapse each bin to the directions occurring an odd number of times in it. Every collapsed bin extends to a linear cut, and a direction can occur in at most $b$ of them. [Scaled packing](capacities/Green51ScaledPlanePacking.lean) · [Slot bound](capacities/Green51RepeatedCutSlots.lean) · [Extension](capacities/Green51CapacitatedCuts.lean) · [Four-relation projective width](FOUR-RELATION-PROJECTIVE-WIDTH.md)

## Extremal examples

Write $g=3t+a$ with $0\le a\le2$. Replace each of the seven Fano directions by a row of $t$ directions with $t-1$ private coordinates. Add $a$ global coordinates, include their unit directions, and toggle all of them on one distinguished entry of each row. Every relation contains whole rows. An odd relation contains an odd number of rows and all $a$ global directions. A Fano line attains length $3t+a$. [Directions](capacities/Green51SharedFanoDirections.lean) · [Relations](capacities/Green51SharedFanoRelations.lean) · [Exact girth and nullity](capacities/Green51SharedFanoGirth.lean)

Take two copies of the eight original vertices, separated by the shared global vector. Each off-diagonal pair is joined by a walk of length $t$, and each corresponding pair by one of length $a$. In one coordinate, after choosing the orientation dictated by parity, the off-diagonal agreements plus three times the diagonal disagreements total at least 24. Summing over coordinates and bounding errors along the walks gives $3k\le(7t+3a)b$. If $k$ and $b$ have opposite parity, appending the parity of each vertex word gives one more cut at the same miss budget. Applying the real-valued bound to that extension gives the exact integer threshold. The two-layer count extends the eight-word Plotkin argument used for the odd subdivisions. [Word bound](capacities/Green51TwoLayerWordBound.lean) · [Walks](capacities/Green51SharedFanoWalks.lean) · [Parity extension](capacities/Green51CutBudgetParity.lean) · [Odd Fano subdivisions](ODD-FANO-SUBDIVISIONS.md)

## Replay

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51CutCoverRatios` in the pinned Formal Conjectures Lake environment.
