# Five abelian Cayley graphs at the top two orders

Let \(M(d)=\lceil(d+1)^2/2\rceil\) be the abelian Moore bound for diameter two. Every undirected Cayley graph on a finite abelian group with degree \(d\), diameter exactly two and at least \(M(d)-1\) vertices is isomorphic to one of the following five circulants.

| Degree | Order | Connection set in the cyclic group of that order | Defect |
| --- | --- | --- | --- |
| 2 | 4 | \(\{\pm1\}\) | One |
| 2 | 5 | \(\{\pm1\}\) | Zero |
| 3 | 8 | \(\{\pm1,4\}\) | Zero |
| 4 | 12 | \(\{\pm2,\pm3\}\) | One |
| 4 | 13 | \(\{\pm1,\pm5\}\) | Zero |

The endpoint uses mathlib's graph isomorphism \(\simeq_g\), degree and diameter. The vertex orders distinguish the rows, and all five witnesses have the indicated parameters. At defect one this upgrades the existence classification to an isomorphism classification, including presentations on noncyclic groups. [All degrees](Green33AllDegreeCayleyTypes.lean) · [Even-degree classification and witnesses](Green33TopCayleyGraphTypes.lean) · [Defect-one existence](DEFECT-ONE-CLASSIFICATION.md) · [Finite Moore bound](FINITE-MOORE-ORDERS.md)

## Small groups and the noncyclic cases

In even degree the unrestricted finite bound excludes \(m\ge3\) throughout the stated range. The ordinary representation inequality and parity leave the two displayed orders in each small dimension. Abelian groups of order four are cyclic or Klein four. In order twelve, quotients of orders four and three combine to give an additive isomorphism to their product. The order-three factor is cyclic. This gives the models \(\mathbb Z/12\) and \((\mathbb Z/2)^2\times\mathbb Z/3\). Prime orders five and thirteen are cyclic. [Group models](Green33SmallAbelianModels.lean)

The odd-degree bound leaves only degree three. The handshaking lemma forces even order. The elementary ordinary-basis bound and the lower cutoff give order eight. At this order the square-order torsion estimate forces cyclicity, and the two admissible connection sets are related by a unit modulo eight. The resulting graph is the eight-cycle with opposite vertices joined. [Odd-degree bound](Green33AbelianOddDegreeGap.lean) · [Order-eight proof](Green33AllDegreeCayleyTypes.lean) · [Lewis, Table 14.1](https://oro.open.ac.uk/79378/1/Thesis%20Robert%20R%20Lewis.pdf)

For each model, finite kernel reduction checks all connection sets with the required size, symmetry and two-step coverage. In the noncyclic groups the proof supplies actual vertex maps to the cyclic graphs and checks injectivity and both directions of adjacency. At order twelve all three noncyclic connection sets give the cyclic graph with steps \(\pm2,\pm3\). An additive isomorphism transports a connection set from the original group to its model, while the final graph isomorphism can cross between distinct group structures. [Finite maps](Green33SmallConnectionTables.lean) · [Transport](Green33SmallCayleyCodes.lean) · [Small graph isomorphisms](Green33SmallGraphIsomorphisms.lean)

He and Zhou exhibited the defect-one cyclic examples and posed the general classification question. Leung and Zhou proved the obstruction at the Moore order for dimensions at least three. Knor, Škrekovski and Tepeh's earlier enumeration of small regular graphs records the order-twelve circulant with steps \(\pm2,\pm3\) and the order-thirteen circulant with steps \(\pm1,\pm5\). The new Lean endpoint combines the finite exclusions with explicit isomorphisms at the surviving sizes. [He and Zhou](https://doi.org/10.1007/s10801-023-01241-7) · [Leung and Zhou](https://doi.org/10.1016/j.jcta.2019.105157) · [Knor, Škrekovski and Tepeh, §4](https://match.pmf.kg.ac.rs/electronic_versions/Match81/n1/match81n1_119-132.pdf#page=12)

The pinned Green 33 assertion asks for arbitrary ordinary bases at a limiting normalized size. Here the generating set is inverse-closed and the order is restricted to the top two possible values. The focused replay starts at **Green33AllDegreeCayleyTypes**. The six new modules passed fresh kernel replay and their objects matched the independent development builds. Verified dependency-closed receipts supplied the other 195 modules, covering 201 in total. Their 23 named axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. The host comparison checked the pinned declaration and the all-degree cyclic specialization. Codex assisted with the formalization. [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean) · [Tracking issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Replay instructions](../README.md#replay)
