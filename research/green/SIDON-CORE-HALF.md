# How many labels of a two-basis can lie in a Sidon set?

At Green’s proposed size, **every Sidon subset of a cyclic almost-cover contains at most half its labels asymptotically**. More precisely, let the cyclic orders `q` tend to infinity, with `|A|/√q → √2` and `|A+A|/q → 1`. For every positive ε, eventually every Sidon subset `I` of `A` satisfies `|I| ≤ (1/2+ε)|A|`. The choice of `I` may depend on the whole set `A`. A cover by two Sidon subsets must use two asymptotically equal parts, with overlap `o(|A|)`. [Uniform half bound](Green33SidonCoreHalf.lean) · [Two-set balance](Green33SidonCoreMajority.lean)

**With no size assumption**, if a set in a finite abelian group of order `q ≥ 10¹⁰` misses at most `q/10,000` sums, then it has more than `5√q/9` labels outside **every** Sidon set in the group. This applies to every ordinary two-basis at those orders. [Finite bound and density-one corollary](Green33SidonCoreUniversal.lean)

## A finite difference count

Write `k = |A|`, `r = |I|`, `s = |A ∖ I|` and `h = q − |A+A|`. For any nonempty Sidon subset `I`,

```text
3q + 1 ≤ k² + 3k + 2s(s−1) + 4h.
```

At Green’s size, divide by `q` to get `liminf s/√q ≥ 1/√2`. Since `k/√q → √2`, at least half the labels must be removed to obtain a Sidon subset, up to a vanishing fraction. The finite inequality retains the linear terms. If `k ≥ 3` and `I` is a strict majority, then `6E + 2h ≥ k−1`, where `E = k(k+1)/2 − |A+A|` counts excess unordered pairs, including repetitions on the diagonal. [Finite theorem](Green33SidonCoreFinite.lean) · [Majority cost](Green33SidonCoreMajority.lean)

To see where the bound comes from, start with `I−I`, which has `r(r−1)+1` residues. For every outside label `u`, adjoin the two sets `u−I` and `I−u`. Two translates with the same orientation and different centers intersect in at most one point by the Sidon property. A point common to `u−I` and `I−v` gives `u+v = i+j` with both `i,j` in `I`. There are at most two such points for a given pair of centers. [Translate intersections](Green33SidonCoreRows.lean)

After `j` outside labels have been added, inserting `u` can lose at most `2j` of the `2r` prospective differences to intersections with parallel translates. The other intersections cost at most four times the number of new pairs `{u,v}` whose sum is already in `I+I`. Each such pair contributes to the increment in `E`, including the case `u=v`. Consequently the final difference set has at least `r(r−1)+1+2rs−s(s−1)−4E` residues. It fits in the ambient group. Substituting the expression for `E` gives the finite inequality. [Difference increments](Green33SidonCoreDifferences.lean) · [Pair count](Green33SidonCoreFinite.lean)

## Why there is also a bound at arbitrary sizes

Put `U = A ∖ I` and write `e` for the number of pairs in `U × I` whose difference is missing from `I−I`. The notebook’s earlier mixed-sum estimate gives

```text
2|A+A| ≤ r²+r+sr+e+s²+s,
e² ≤ (q−|I−I|)(sr+s²).
```

The first bound counts pure sums from `I`, fresh sums from `U+I`, and pure sums from `U`. If `s ≤ 5√q/9`, the finite difference inequality forces `r > (79/80)√q` under the stated modulus and hole thresholds. Thus few differences of `I` are missing. Splitting at `r = (99/100)√q` bounds `e/q` by `3/20` below the split and by `2/15` above it. In either range the mixed-sum estimate contradicts the assumed coverage. These constants certify the stated lower bound for every group above the threshold. [Mixed-sum certificate](Green33SidonCoreMixed.lean) · [Earlier incidence estimate](Green33SidonLayerRepairs.lean) · [Five-ninths proof](Green33SidonCoreUniversal.lean)

## Pinned statement and verification

The Lean equivalence `Green33SidonCore.pinned_iff` says that at each positive size tolerance ε, Green’s question is unchanged if the same witnesses must also satisfy the `1/2+ε` bound on every Sidon subset. A Lean type comparison checked the left-hand side against the declaration type of `Green33.green_33`. The ordinary sumset includes diagonal pairs, and `IsSidon` is the upstream predicate requiring uniqueness of unordered pairs including diagonals. The existence of witnesses remains open. [Checked equivalence](Green33SidonCoreBounds.lean) · [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49) · [Pinned Sidon predicate](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjecturesForMathlib/Combinatorics/Basic.lean#L66-L69)

Erdős and Freud studied quasi-Sidon sets in intervals and constructed one using two reflected Sidon pieces. The notebook’s earlier hereditary estimate applies to arbitrary bounded representation caps above the `√q` scale. The present half bound concerns exact Sidon subsets and all cyclic orders. [Erdős and Freud](https://doi.org/10.1016/0022-314X%2891%2990083-N) · [Hereditary estimate](HEREDITARY-TAIL.md) · [Ruzsa graph placement at special orders](RUZSA-REFLECTION-RIGIDITY.md)

Direct enumeration checked the finite inequality for all 250,918 pairs `∅ ≠ I ⊆ A` with `I` Sidon in cyclic orders 2 through 12. The focused independent kernel replay of `Green33SidonCoreBounds` covers 15 notebook modules. All 16 new axiom reports use at most `propext`, `Classical.choice` and `Quot.sound`. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
