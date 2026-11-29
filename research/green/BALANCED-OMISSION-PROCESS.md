# Where a balanced colouring misses a sum

Let \(N=2^n\), and take a uniformly random labelled partition of \(\mathbb F_2^n\) into \(L=L_n\) colours \(C_i\). The first \(N\bmod L\) colours have \(\lfloor N/L\rfloor+1\) points each. The others have \(\lfloor N/L\rfloor\). The grid \(U_n\) has one site for each colour and each nonzero direction, so \(M_n=|U_n|=L(N-1)\). Mark \((i,z)\) when \(z\notin C_i+C_i\).

Suppose \(L\ge1\), \(L\le N\) eventually, and \(N/(2L^2)-\log M_n\to t\in\mathbb R\). Put \(\lambda=e^{-t}\). The total variation distance from the set of marked sites to independently marking each grid site with probability \(\lambda/M_n\) tends to zero. This gives one error bound for every event on the full labelled grid at each dimension, including events that change with \(n\). [Total variation](balanced-omission-process/Green51BalancedProcessWindow.lean.in) · [Uniform event bound](balanced-omission-process/Green51BalancedSubsetEvents.lean.in)

Fix an integer \(b\ge0\). The probability of exactly \(b\) omissions tends to \(e^{-\lambda}\lambda^b/b!>0\). Conditional on that count, the difference between the probability of any family \(E\subseteq\binom{U_n}{b}\) and \(|E|/\binom{M_n}{b}\) tends to zero uniformly over \(E\). In finite samples the conditional discrepancy is at most twice the unconditional total variation distance divided by the probability of the count. [Conditional estimate](balanced-omission-process/Green51ConditionalConfigurationBound.lean.in) · [Uniform locations](balanced-omission-process/Green51UniformOmissionLocations.lean.in) · [Earlier count theorem and integer colour schedules](BALANCED-COLOUR-DIAMETER.md)

The proof starts with the uniform inclusion estimates for any fixed number of specified omissions. For a prescribed \(b\)-set \(S\), apply the finite alternating sieve to the number of further omissions outside \(S\), restricting every term to outcomes containing \(S\). This gives \(M_n^b\Pr(D_n=S)\to\lambda^b e^{-\lambda}\), uniformly over \(S\). On each fixed cardinality level the actual law and the independent product law consequently have common mass tending to the same Poisson probability. These probabilities sum to one, which controls the contribution from all larger levels. [Rooted sieve](balanced-omission-process/Green51RootedOmissionSieve.lean) · [Uniform atom estimates](balanced-omission-process/Green51UniformConfigurationErrors.lean) · [Variation proof](balanced-omission-process/Green51OmissionProcessVariation.lean)

Uniformly choosing a subset of a prescribed size and independently choosing generators both have precedents in the diameter problem for random Cayley graphs. Godbole, Lim, Lyzinski and Triantafillou used Poisson approximation for an additive basis sampled in a cyclic group or interval. Arratia, Goldstein and Gordon developed total variation approximations for dependent rare-event processes. Here the joint inclusion estimates come from the exact disjoint colour quotas. [Fixed-size generators](https://dmtcs.episciences.org/en/articles/588) · [Christofides, Markström and Savvidou](https://arxiv.org/abs/2605.29457) · [Random additive bases](https://arxiv.org/abs/1110.1745) · [Arratia, Goldstein and Gordon](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf)

A direct enumeration checked the identity between total variation and maximal event discrepancy on 13,518 partitions over five small grids. For example, two colours on 16 points produce 136 distinct omission sets from 12,870 balanced partitions. Both colours always miss exactly the same directions there. The limiting theorem concerns a growing number of colours in the specified window.

## Replay

Follow the [affine multiplicity replay instructions](AFFINE-SUM-MULTIPLICITY.md#replay) for the pinned Formal Conjectures environment and TCSlib checkout. From the Formal Conjectures checkout, run

```sh
work=$(mktemp -d)
lake env python3 "$NOTEBOOK/research/green/affine-sum-multiplicity/replay-affine-multiplicity" \
  "$TCS" "$work/bonami" --notebook "$NOTEBOOK" --modules Green51UniformOmissionLocations
```
