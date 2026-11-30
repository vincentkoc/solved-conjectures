# Four private coordinates in the Green 51 matching bound

For fixed \(c>0\) with \(1<2\pi c^2<77/51\), every sufficiently large dimension \(n\) satisfies
\[
\operatorname{guaranteedMaxCosetDim}(n,1/2-c/\sqrt n)=n-2.
\]
The previous matching estimate had upper endpoint \(409/271\). The value \(2\pi c^2=80/53\) lies strictly between the two endpoints. Kohlmeyer and Kruer proved bounded codimension for every fixed \(c\). The present estimate determines the exact codimension on the displayed open interval. [Canonical dimension theorem](sumset-four-coordinate-matchings/Green51PrivateParityThreshold.lean) · [Previous matching bound](PRIVATE-STAR-DEFICITS.md) · [Kohlmeyer and Kruer](https://liamkruer.com/assets/work/conjectures/problems/green-51/paper/proof.pdf)

## What four parity coordinates can preserve

Take one copy of \(K_6\). Each of four coordinates marks a set \(H\) of its edges. A matching outputs the coordinates that mark an odd number of its edges. Suppose every matching outputs at least as many coordinates as it has edges. Choose one of the 15 perfect matchings uniformly. Keep it with probability \(4/7\). With probability \(1/7\) each, drop its first, second or third edge.

Write \(n_j(H)\) for the number of perfect matchings meeting \(H\) in \(j\) edges, and set \(C(H)=3n_0(H)+2n_2(H)+n_3(H)\). The probability that \(H\) outputs one is \(6/7-2C(H)/105\). If the four coordinates preserve all matching sizes, their scores sum to at least seven. In particular, the sum of their losses from \(6/7\) is at least \(2/15\). [Identification of the parity score](sumset-four-coordinate-matchings/Green51EncodedMatchingBias.lean) · [Four-coordinate inequality](sumset-four-coordinate-matchings/Green51FourPrivatePenalty.lean)

The finite proof represents each edge set by its fifteen incidence bits. Exactly six masks score below three. They are the six full vertex stars. Fifteen more score below six. Each of those scores three. In total 106 masks score below seven. Order the four scores. A total below seven would give either three stars and a fourth mask of score below seven, or two stars and two of the other score-three masks. Neither case preserves every matching. The masks attaining each of the three score cutoffs are checked together by arithmetic on 32,768-bit words. The proof that reads a single bit identifies that calculation with the score of the corresponding edge set. [Packed counter](sumset-four-coordinate-matchings/Green51PackedParityCounter.lean) · [Score tables](sumset-four-coordinate-matchings/Green51SixPairBitMasks.lean) · [Four-coordinate exclusions](sumset-four-coordinate-matchings/Green51FourParityCode.lean)

## The dimension bound

Let \(B\) disjoint six-vertex blocks expand every matching into \(e\) coordinates. Write \(s\) for the number shared by at least two blocks. On private coordinates, let \(U\) be the sum of the losses from \(6/7\) in the experiment above. A shared coordinate outputs one with probability at most \(36/49\), which gives
\[
(18/7)B+U\le (6/7)e-(6/49)s.
\]
In a block with \(p\) private coordinates choose a matching of private deficit \(\delta\). At \(p=0,1\) a perfect matching suffices. At \(p=2,3\) use the existing two- and three-coordinate deficit bounds. For \(p=4\), either some matching loses at least one private coordinate, or the block contributes at least \(2/15\) to \(U\). At \(p\ge5\) choose the empty matching. Summing gives \(5B\le e+s+15U/2\). Eliminating \(s\) yields \(26B+2U/3\le8e\), in particular \(13B\le4e\). If \(N\) counts private coordinates whose marked edges are outside the six full stars, then \(2N\le105(4e-13B)\). Equality in the support bound forces every private coordinate to mark a full star. [Stability at equality](sumset-four-coordinate-matchings/Green51NearTightPrivateStars.lean) [Private occupancy](sumset-four-coordinate-matchings/Green51PrivateBiasBalance.lean) · [Matching budget](sumset-four-coordinate-matchings/Green51PrivateMatchingBalance.lean)

In the six-point reduction \(B=\lfloor w/6\rfloor\). The shortest odd circuit has size \(m\) with \(4m\le w+6e+6\) and \(e+m\le n+1\), so \(154m\le102n+245\). Write \(h_j=1/2-\binom{2k}{k}/(2\cdot4^k)\), with \(k=\lfloor j/2\rfloor\). Then the finite codimension is exactly two whenever \(n\ge2\), \(102n+245<154(2s+3)\), and \(h_{2s}<\alpha\le h_n\). At dimension \(4096\) this lowers the certified threshold from \(h_{2714}\) to \(h_{2712}\). [Rank estimate](sumset-four-coordinate-matchings/Green51PrivateParityRank.lean) · [Finite endpoint](sumset-four-coordinate-matchings/Green51PrivateParityThreshold.lean)

Independent qualification checked 84 notebook source hashes and 87 kernel objects. There were 10 prior dependency-closed receipts and 77 fresh checks, including both pinned host modules and the literal comparison. The 17 new modules matched independently compiled objects byte for byte. All 39 new declarations and 367 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51PrivateParityThreshold
~~~
