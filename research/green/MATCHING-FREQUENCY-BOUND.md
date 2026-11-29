# Matching frequencies in the Green 51 coefficient bound

For fixed $c>0$ with
$$
1<2\pi c^2<\frac32+\frac1{390},
$$
the largest affine dimension guaranteed in $A+A$ at density $1/2-c/\sqrt n$ is $n-2$ in all sufficiently large dimensions $n$. In particular $2\pi c^2=3/2+1/400$ qualifies. The earlier matching estimate gave the smaller increment $1/86430$. The optimal upper endpoint of the codimension-two interval remains open. [Density theorem](Green51MatchingFrequencyDensity.lean) · [Earlier six-point bound](SIX-POINT-CIRCUIT-BOUND.md) · [Pinned problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

The finite statement uses $h_j=1/2-\binom{2k}{k}/(2\cdot4^k)$ with $k=\lfloor j/2\rfloor$. For $n\ge2$ and $390n+929<586(2s+3)$, every density $h_{2s}<\alpha\le h_n$ gives $F(n,\alpha)=n-2$. At $n=4096$ this reaches $h_{2726}<\alpha\le h_{4096}$. The lower guarantee is a linear subspace. [Finite statements](Green51MatchingFrequencyDensity.lean)

## A sharp cancellation probability

Give each edge in $B$ disjoint six-vertex complete graphs a subset of $e$ coordinates. Assume that for every matching $M$, at least $|M|$ coordinates occur an odd number of times on its edges. The following bound holds with $d=e-3B$.
$$
B\le16d.
$$
Choose one of the 15 perfect matchings independently in each block. Give its three edges independent tags uniform on the three nonzero vectors of $\mathbb F_2^2$. Each block thus has 405 equiprobable assignments. Summing the two bit coordinates separately shows that at most $d$ coordinates have total tag zero for any assignment. [Support bound](Green51MatchingTagAssignments.lean) · [Matching excess](Green51FrequencyRank.lean)

Fix a coordinate occurring on at least one edge of a block. Each nonzero tag sum has the same frequency and occurs in at least 27 assignments. A single marked edge belongs to three perfect matchings. Two distinct edges occur in a union of at least five matchings. Whenever a matching hits the marked edges, at least six of its 27 taggings give any specified nonzero sum. [Local frequencies](Green51SixMatchingFrequencies.lean)

Suppose the coordinate occurs in two blocks. In either block its four output counts are $(a,u,u,u)$ with $a+3u=405$ and $u\ge27$. Write $(b,v,v,v)$ for the other block. Of the $405^2$ pairs of assignments, $ab+3uv$ produce sum zero and $av+bu+2uv$ produce each nonzero sum. Both counts are at least $10935=405^2/15$. Thus however the other blocks are tagged, the shared coordinate vanishes on at least a fifteenth of assignments. A five-edge star in one block and a single edge in the other attain equality for sum zero. [Pair count](Green51TwoTagFrequencies.lean) · [Exact example](Green51SharpMatchingCancellation.lean)

Double counting now bounds the number $s$ of shared coordinates by $15d$. A block with $p$ private coordinates has a matching whose private output weight falls short of its size by some $\delta$ satisfying $4\le p+2\delta$. For $p\le2$ use a perfect matching. For $p=3$ the six-vertex Kneser obstruction gives $\delta\ge1$. For $p\ge4$ the empty matching suffices. Join those matchings across the blocks. Their total private deficit is at most $s$, and the private coordinates together number at most $e-s$. Therefore $4B\le e+s$, giving $B\le16d$. [Shared coordinates](Green51SharedMatchingFrequency.lean) · [Private-coordinate accounting](Green51MatchingPrivateCharge.lean) · [Lovász's Kneser theorem](https://www.sciencedirect.com/science/article/pii/0097316578900225)

## Rank and density

In the circuit reduction, failure of linear four-colourability produces a shortest odd circuit of length $g_0$, $e\le n-g_0+1$ extra coordinates and $w$ residual vertices with $4g_0\le w+6e+6$. Apply the matching bound to $B=\lfloor w/6\rfloor$ blocks and use $w\le6B+5$. This gives $586g_0\le390n+929$. Consequently directions of odd girth at least $g$ with $390n+929<586g$ avoid the common kernel of two linear forms. [Circuit reduction](Green51SixPointRank.lean) · [Improved rank bound](Green51FrequencyRank.lean)

The general transfer accepts any four-colouring criterion $an+B_0<mg$ with positive integers $a,m$. It gives eventual exact codimension two whenever $1<2\pi c^2<m/a$. The additive rank constant $B_0$ affects the dimension at which the conclusion begins. This recovers both six-point estimates through the same density proof. Sanders supplies the classical near-half context. [Rank-to-density transfer](Green51DensityRankTransfer.lean) · [Sanders](https://arxiv.org/abs/1003.5649)

Run `lake env python3 /path/to/solved-conjectures/scripts/replay-research Green51MatchingFrequencyDensity Green51SharpMatchingCancellation` from the pinned Formal Conjectures checkout.
