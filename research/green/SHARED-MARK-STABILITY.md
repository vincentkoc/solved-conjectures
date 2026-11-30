# Shared matching coordinates in the Green 51 dimension bound

For each fixed \(c>0\) with \(1<2\pi c^2<174/115\), the minimum over sets \(A\subseteq\mathbb F_2^n\) of density at least \(1/2-c/\sqrt n\) of the largest affine dimension in \(A+A\) equals \(n-2\) for all sufficiently large \(n\). Every such sumset contains a linear subspace of codimension at most two. At dimension \(10{,}000\), the finite result gives exact dimension \(9{,}998\) for \(h_{6608}<\alpha\le h_{10000}\), where \(h_j=1/2-\binom{2k}{k}/(2\cdot4^k)\) and \(k=\lfloor j/2\rfloor\). Kohlmeyer and Kruer proved bounded codimension for every fixed \(c\). [Exact dimension](sumset-shared-mark-stability/Green51MatchingProbeThreshold.lean) · [Previous interval](PRIVATE-MATCHING-MIXING.md) · [Kohlmeyer and Kruer](https://liamkruer.com/assets/work/conjectures/problems/green-51/paper/proof.pdf)

Each of \(B\) blocks is a copy of \(K_6\). Each output coordinate marks a set of edges in each block. Its output is one when an odd number of marked edges occur among the selected matchings. Suppose every choice of matchings outputs at least as many coordinates as the total number of selected edges. Write \(e\) for the number of available coordinates, \(s\) for the number shared by at least two blocks, and \(P\) for the total number private to one block.

## Six matching choices

If exactly three private coordinates each mark a full vertex star, choose three vertices containing their centres. Pair those vertices with the other three. For each outside vertex \(i\), take the edge between the other two outside vertices, either alone or with the edge joining \(i\) to its partner. The six equally likely matchings have mean size \(3/2\). Each private star contributes on exactly one choice, and every full vertex star contributes on either one or five choices. This also covers repeated private centres. [Six matching choices](sumset-shared-mark-stability/Green51SixStarTrials.lean)

In every other block, one choice is a fixed perfect matching. The other five choices repeat a suitable matching or take the five consecutive pairs of an odd walk of disjoint neighboring edges. On such a walk every edge marking has some consecutive pair of equal marks. One of these pairs, or a singleton from the three-star construction, supplies a separate probe with no private output. Blocks using a repeated matching have empty probe. [Anchored trials](sumset-shared-mark-stability/Green51AnchoredMatchingTrials.lean) · [Choice by private support](sumset-shared-mark-stability/Green51AnchoredBlockChoice.lean)

## Counting shared outputs

A shared coordinate is called inefficient here if it meets three or more blocks, or if it meets exactly two blocks and neither marking is a full star. Write \(b\) for their number. For every other shared coordinate hit by the joint probes, the probability of a hit in the full random trial is at most \(5/6\). If its full star occurs on all six choices, that block has empty probe and the partner is hit on at least one of its choices. In the remaining case the full star occurs on one to five choices, so the absolute mean of its parity sign is at most \(2/3\). Independence gives the claimed probability bound. [Sign estimate](sumset-shared-mark-stability/Green51AnchoredTrialSigns.lean)

Let \(\delta_i\) be the expected matching size less the number of private outputs in block \(i\), and let \(q_i\) be the number of edges in its probe. Expansion with just the probes forces at least \(\sum_i q_i\) shared hits. Consequently \(6\sum_i\delta_i+\sum_iq_i\le6s+b\). Combining this bound with the partial-matching parity losses, the private support budget and the five-choice walk estimate gives \(177B\le53e\). The three-star trials also give \(894B+3b\le268e\). In particular \(53b\le18B+268(53e-177B)/3\). [Shared budget](sumset-shared-mark-stability/Green51AnchoredProbeBudget.lean) · [Combined inequality](sumset-shared-mark-stability/Green51MatchingProbeSupport.lean) · [Four-coordinate minimum](EXACT-FOUR-MATCHING-LOSS.md)

If no linear four-colouring of the forbidden directions exists, the shortest odd circuit has length \(m\) satisfying \(696m\le460n+1109\). This transfers the joint budget to the finite and limiting dimension bounds above. [Rank estimate](sumset-shared-mark-stability/Green51MatchingProbeRank.lean)

Independent finite checks covered all 32,768 edge markings, 540 assignments of three private centres and 655,360 combinations of an edge mark with a singleton probe. The two-block cap held in all 95,424 finite sign and probe cases in which the probe hits. The final rank and inefficiency estimates passed 629,296 integer budgets.

Independent qualification checked 122 notebook source hashes and 125 kernel objects. There were 96 prior dependency-closed receipts and 29 fresh checks, including both pinned host modules and the literal comparison. The 19 new modules matched independently compiled objects byte for byte. All 64 new declarations and 477 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51MatchingProbeThreshold
~~~
