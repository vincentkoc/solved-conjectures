# Partial matchings and exact codimension two

Let $F(n,\alpha)$ be the minimum, over sets $A\subseteq\mathbb F_2^n$ of density at least $\alpha$, of the largest dimension of an affine subspace in $A+A$. For every fixed $c>0$ with

$$
1<2\pi c^2<\frac{149}{99}=\frac32+\frac1{198},
$$

we have $F(n,1/2-c/\sqrt n)=n-2$ for all sufficiently large $n$. For example, $2\pi c^2=3/2+1/200$ exceeds the previous endpoint $3/2+1/390$. Kohlmeyer and Kruer proved bounded codimension for every fixed $c$ in this regime. The optimal codimension for general $c$ is still undetermined. [Lean theorem](Green51PartialMatchingDensity.lean) · [Previous matching bound](MATCHING-FREQUENCY-BOUND.md) · [Kohlmeyer and Kruer](https://liamkruer.com/assets/work/conjectures/problems/green-51/paper/proof.pdf) · [Faldor’s formalization](https://github.com/lefttosolve2/open-math-agents/pull/5448) · [Sanders on Green's near-half problem](https://arxiv.org/abs/1003.5649)

## The six-vertex calculation

Give each edge of each of $B$ disjoint copies of $K_6$ a subset of $e$ coordinates. Require every matching to have at least as many coordinates of odd multiplicity as it has edges. Write $d=e-3B$, and let $s$ count coordinates appearing in two or more blocks. Then $s\le7d$ and $B\le8d$. [Matching budget](Green51PartialMatchingBudget.lean) · [Block bound](Green51PartialMatchingRank.lean)

Independently in each block, choose one of the 15 perfect matchings. Of seven equiprobable subsequent choices, four retain all three edges and three omit a specified edge. The expected number retained is $18/7$. For a marked set of edges $H$, give the retained matching sign $(-1)^t$ when it contains $t$ marked edges. For a perfect matching with $j=0,1,2,3$ marked edges before deletion, the sum of its seven signs is respectively $7,-5,3,-1$. Across all 105 choices every nonempty $H$ has signed sum between $-75$ and $69$. A full vertex star and a single edge attain the endpoints. [Local signs](Green51PartialMatchingSigns.lean)

Here is the upper bound without enumerating edge masks. Write $a=|H|$, $t_b=|H\cap b|$ for a perfect matching $b$, and $d_v$ for the marked degree of vertex $v$. Counting ordered pairs of marked edges gives

$$
\sum_b t_b=3a,\qquad \sum_v d_v=2a,\qquad
\sum_b t_b^2+\sum_v d_v^2=a^2+4a.
$$

Two distinct edges share either one matching or one vertex. A repeated edge contributes three matchings and two vertices. Subtract each local signed sum from seven and divide by four. The resulting costs at $t=0,1,2,3$ are $0,3,1,2$. Twice the cost is at least both $t$ and $11t-5t^2$. The first inequality gives total cost at least nine for $a\ge6$. For $1\le a\le5$, use the second together with $d_v^2\ge d_v$ and $d_v^2\ge3d_v-2$ in the moment identity. The total signed sum is therefore at most $105-4\cdot9=69$. [Incidence moments](Green51MatchingIncidenceMoments.lean)

A used block has mean sign in $[-5/7,23/35]$. Independent signs multiply. Products of two numbers in this interval are at least $-23/49$ and at most $23/35$, so any coordinate used by two or more blocks has odd multiplicity with probability at most $36/49$. Every other coordinate has probability at most $6/7$. Averaging the matching expansion gives $18B/7\le 6e/7-6s/49$, hence $s\le7d$. The private-coordinate inequality $4B\le e+s$ gives $B\le8d$. [Product estimate](Green51PartialMatchingBias.lean) · [Private-coordinate inequality](Green51MatchingPrivateCharge.lean)

## Finite dimension bound

If the common kernel of two linear forms cannot avoid the given directions, the circuit reduction supplies a shortest odd circuit of length $g_0$, $e\le n-g_0+1$ extra coordinates, and $w$ residual vertices satisfying $4g_0\le w+6e+6$. Use $B=\lfloor w/6\rfloor$, $25B\le8e$, and $w\le6B+5$. This yields $298g_0\le198n+473$. [Odd-circuit reduction](Green51SixPointRank.lean) · [Four-colour conclusion](Green51PartialMatchingRank.lean)

Write $h_j=1/2-\binom{2k}{k}/(2\cdot4^k)$ for $k=\lfloor j/2\rfloor$. Whenever $n\ge2$ and $198n+473<298(2s+3)$, the interval $h_{2s}<\alpha\le h_n$ has $F(n,\alpha)=n-2$. At $n=4096$ the lower endpoint is $h_{2722}$, improving $h_{2726}$. [Finite interval](Green51PartialMatchingDensity.lean) · [General density transfer](Green51DensityRankTransfer.lean)

Run `lake env python3 /path/to/solved-conjectures/scripts/replay-research Green51PartialMatchingDensity` from the pinned Formal Conjectures checkout.
