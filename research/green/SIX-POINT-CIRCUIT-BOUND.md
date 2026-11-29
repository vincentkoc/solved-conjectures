# Six-point blocks in Green 51

For every fixed $c>0$ with
$$
1<2\pi c^2<\frac32+\frac1{86430},
$$
the guaranteed affine dimension in $A+A$ at density $1/2-c/\sqrt n$ is exactly $n-2$ for every sufficiently large $n$. The earlier result included $2\pi c^2=3/2$ for every $n\ge4$. The interval above includes, for example, $2\pi c^2=3/2+1/100000$. Counting all tagged perfect matchings [increases the increment to 1/390](MATCHING-FREQUENCY-BOUND.md). The maximum coefficient giving codimension two remains open. [Lean theorem](Green51SixPointDensity.lean) · [Earlier endpoint](CLOSED-SQUARE-ROOT-ENDPOINT.md) · [Pinned formulation](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

There is also a finite test. Put $h_j=1/2-\binom{2k}{k}/(2\cdot4^k)$ with $k=\lfloor j/2\rfloor$. If $n\ge2$, $h_{2s}<\alpha\le h_n$, and $86430n+205274<129646(2s+3)$, then $F(n,\alpha)=n-2$. At rank $262144$ this reaches $h_{174760}<\alpha\le h_{262144}$, two below the previous cutoff index $174762$. A linear subspace attains the lower guarantee. The upper bound uses the Hamming ball. Sanders studied the near-half density regime. Kohlmeyer and Kruer give a bounded-codimension result at fixed square-root scale. [Finite and asymptotic statements](Green51SixPointDensity.lean) · [Sanders](https://arxiv.org/abs/1003.5649) · [Kohlmeyer and Kruer](https://liamkruer.com/assets/work/conjectures/problems/green-51/paper/proof.pdf)

## A matching bound

Take $B$ disjoint copies of the complete graph on six vertices. Give every edge a subset of $e$ coordinates. Suppose the symmetric difference of the labels on any vertex-disjoint matching $M$ has size at least $|M|$. Then
$$
e\ge3B,\qquad B\le3601(e-3B).
$$
Both estimates allow a coordinate to occur on edges in different blocks. [Matching bound](Green51SixBlockExpansion.lean)

Write $d=e-3B$. In each block choose one of five perfect matchings, and give its three edges nonzero tags in the binary plane. The 30 choices use equal tags or distinct tags, together with three cyclic rotations. Let $U,V$ be the chosen edges on which the first and second tag coordinates are nonzero. Applying the matching hypothesis to $U,V,U\mathbin{\triangle}V$ shows that at least $3B$ of the output coordinates have nonzero total tag. Thus at most $d$ outputs vanish for each assignment. [Two-bit expansion](Green51TwoBitExpansion.lean) · [Tag assignments](Green51SixPointMatchings.lean) · [Global support](Green51SharedCoordinateBudget.lean)

A coordinate present in a block can produce any nonzero tag there. If it occurs in two blocks, those two choices can cancel any sum contributed by the other blocks. At least one of the $30^2$ choices makes its total zero, so double counting bounds the number of shared coordinates by $900d$. [Two-site count](Green51TwoSiteCounting.lean) · [Cancellation](Green51SharedCoordinates.lean)

Call a coordinate private if it occurs in just one block. Suppose at most three private coordinates suffice for all matchings in a block. A perfect matching must use all three coordinates in its symmetric difference. Deleting one edge and applying the two-edge bound forces that edge to carry a single private coordinate. Disjoint edges must carry different coordinates. This would give a three-colouring of $KG(6,2)$, which has chromatic number four. The Lean proof uses the elementary six-vertex case of Lovász's Kneser theorem. Each class of four or more intersecting pairs lies in a star, and deleting its centre leaves too many pairs for the other two classes. [Private matching deficit](Green51PrivateMatchings.lean) · [Six-vertex proof](Green51SixVertexPairs.lean) · [Lovász](https://www.sciencedirect.com/science/article/pii/0097316578900225)

In each block with at most three private coordinates choose a matching that loses at least one unit of private weight. Their union is a matching. Each shared coordinate can contribute at most one to its weight, so at most $900d$ blocks can have this deficit. All other blocks have at least four private coordinates. The inequality $4(B-900d)\le e=3B+d$ gives the bound. [Private-coordinate count](Green51ExclusiveCoordinateBudget.lean)

## From a circuit to a subspace

Let $C$ be a shortest odd circuit of missing directions in $\mathbb F_2^n$. A direction has a circuit support $S_i\subseteq C$ and an extra basis support $Q_i\subseteq Z$, with $e=|Z|\le n-|C|+1$. A pair of circuit coordinates absent together from every $S_i$ gives two linear functionals whose common kernel avoids all missing directions. Assume every pair occurs. Remove triples from individual rows until the residual set $W$ meets each row in at most two points. The row union bound gives $4|C|\le|W|+6e+6$. [Circuit reduction](Green51ResidualCircuitTriples.lean) · [Coordinate functionals](Green51BoundaryCoordinates.lean)

Partition all but at most five vertices of $W$ into six-point blocks. Each edge has a witness row whose intersection with $W$ equals its two endpoints. A matching of $t$ edges retains all $2t$ endpoints in the parity sum, and the circuit inequality forces at least $t$ extra coordinates in the parity sum of its $Q$ labels. The matching bound now gives $129646|C|\le86430n+205274$. Consequently odd girth $g$ with $86430n+205274<129646g$ guarantees a common kernel of codimension at most two. The density threshold supplies the required odd girth. [Endpoint comparison](Green51CircuitBlockEdges.lean) · [Rank theorem](Green51SixPointRank.lean)

Run `lake env python3 /path/to/solved-conjectures/scripts/replay-research Green51SixPointDensity` from the pinned Formal Conjectures checkout.
