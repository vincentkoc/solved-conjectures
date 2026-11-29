# When every colour in a balanced partition covers the cube

Let \(N=2^n\). Paint the binary cube uniformly with \(L\) labelled colours subject to prescribed sizes. The first \(N\bmod L\) colours get \(\lfloor N/L\rfloor+1\) points each and the others get \(\lfloor N/L\rfloor\). Write \(C_i\) for colour \(i\). Count the pairs \((i,z)\) with \(z\ne0\) and \(z\notin C_i+C_i\). For any sequence \(1\le L=L_n\le N\) eventually, if
\[
\frac{N}{2L^2}-\log\!\big(L(N-1)\big)\longrightarrow t,
\]
the probability of exactly \(b\) missing pairs tends to \(e^{-\lambda}\lambda^b/b!\) for each fixed \(b\ge0\), where \(\lambda=e^{-t}\). In particular, the probability that **every** \(C_i+C_i\) equals the cube tends to \(\exp(-e^{-t})\). [Missing pair count](balanced-colour-diameter/Green51BalancedCubePoissonWindow.lean.in) · [Simultaneous coverage](balanced-colour-diameter/Green51CompleteBalancedSumsets.lean.in)

Every real \(t\) occurs with an explicit integer schedule. Set \(B=3\log N-\log\log N-\log 3+2t\). For large \(N\), choose \(L=\lfloor\sqrt{N/B}\rfloor\). Rounding changes the load \(N/(2L^2)\) by \(o(1)\). This identifies both the leading scale \(\sqrt{N/(3\log N)}\) and the logarithmic correction needed for a nondegenerate limit. All logarithms are natural. [Integer schedule](balanced-colour-diameter/Green51CalibratedColourCounts.lean) · [Realization](balanced-colour-diameter/Green51RealizedColourWindows.lean.in)

The finite estimate applies after earlier colours have been revealed. Take a subset \(A\) of a binary group of order \(N\), at most \(ck\) deleted points, and \(r\) prescribed nonzero directions. For a uniform \(k\)-subset \(S\) of \(A\), let \(Q\) be the probability that \(S+S\) misses all those directions. If \(k\ge1\) and \(2(c+r+1)k\le N\), then \(Q>0\) and
\[
\left|\log Q+\frac{rk(k-1)}{2N}\right|
\le \frac rN+
 \bigl(r(c+r+1)+4rc+8r^2\bigr)\frac{k^3}{N^2}.
\]
To bound the number of possible extensions of an avoiding set, count the forbidden translates. A deleted vertex costs one incidence and two translates hitting the same vertex cost a pair incidence. Removing the distinguished one or two points bounds these costs by the corresponding counts in two smaller layers. Relabelling only the unused domain leaves the previously exposed colours fixed. This gives uniform intersection estimates even when prescribed omissions share a colour or a direction. Summing over distinct pairs and applying the finite alternating bounds gives all the point probabilities. [Conditional estimate](balanced-colour-diameter/Green51ConditionalOmissionProbability.lean) · [Exact conditioning](balanced-colour-diameter/Green51SuccessiveCellConditioning.lean) · [Joint events](balanced-colour-diameter/Green51PrescribedOmissions.lean)

For a finite comparison, the \(12{,}870\) balanced labelled two-colour partitions of the 16-point cube have respectively \(0,2,4,16\) missing pairs with counts \(10{,}080,1{,}920,840,30\). The probability space here is a single partition of the cube into disjoint fibres. Christofides and Markström studied diameter-two thresholds for a random generating set with elements sampled independently. Lladser, Potočnik, Širáň and Wilson treated uniform generating sets of fixed size. Godbole, Lim, Lyzinski and Triantafillou proved sharp thresholds by Poisson approximation for one randomly sampled additive basis in their modular and truncated interval models. The notebook's earlier critical-window proof gives the single-set point-probability sieve used here. The unrestricted extremal Green 51 value remains open. [Christofides and Markström](https://arxiv.org/abs/1108.3547) · [Lladser, Potočnik, Širáň and Wilson](https://dmtcs.episciences.org/en/articles/588) · [Random additive bases](https://arxiv.org/abs/1110.1745) · [Single-set sieve](CRITICAL-MISSING-DIRECTIONS.md)

## Replay

Follow the [affine multiplicity replay instructions](AFFINE-SUM-MULTIPLICITY.md#replay) for the pinned Formal Conjectures environment and TCSlib checkout. From the Formal Conjectures checkout, run

```sh
work=$(mktemp -d)
lake env python3 "$NOTEBOOK/research/green/affine-sum-multiplicity/replay-affine-multiplicity" \
  "$TCS" "$work/bonami" --notebook "$NOTEBOOK" \
  --modules Green51RealizedColourWindows Green51OmissionRelativeLimit
```
