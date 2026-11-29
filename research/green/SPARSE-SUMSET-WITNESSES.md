# Sparse witnesses inside dense binary sumsets

Put \(N=2^n\). For every sufficiently large \(n\), every \(A\subseteq\mathbb F_2^n\) with \(|A|\ge N/2\) contains a subset \(C\) whose sumset covers an affine hyperplane and whose size satisfies
\[
 \lfloor\log_{16}n\rfloor (|C|-1)^2 \le 4n(n+1)N .
\]
For each fixed \(c\ge0\), there is also a fixed \(b\) such that every input of density at least \(1/2-c/\sqrt n\) has a subset \(C\) with \((|C|-1)^2\le 2n(n+1)N\) whose sumset covers a **linear** subspace of codimension at most \(b\). Both bounds let the subset and the subspace depend on \(A\). [Half density](sparse-sumset-witnesses/Green51HalfDensitySparseSubbasis.lean.in) · [Near half density](sparse-sumset-witnesses/Green51NearHalfSparseLinearSubbasis.lean.in)

If \(C+C\) contains a nonempty affine flat of codimension at most \(b\), then \(2^{n-b}\le1+\binom{|C|}{2}\). Consequently, along every sequence of inputs satisfying the density condition, the least eligible subset size \(K_n\) has \(\log K_n/n\to(\log 2)/2\). At half density the minimum is over affine witnesses of codimension at most one. In the near-half result it is over linear witnesses at the stated fixed codimension budget. The polynomial factor between the upper and lower size bounds remains open here. [Pair count](sparse-sumset-witnesses/Green51SparseSubbasisLowerBound.lean) · [Affine minimum](sparse-sumset-witnesses/Green51HalfDensitySubbasisExponent.lean.in) · [Linear minimum](sparse-sumset-witnesses/Green51NearHalfSubbasisExponent.lean.in)

## Extraction from popular sums

Suppose that every \(z\in D\) has at least \(s>0\) ordered representations in \(A+A\). There is a \(C\subseteq A\) with \(D\subseteq C+C\) and
\[
 |C|\le |A|\sqrt{2(n+1)/s}+1 .
\]
Sample points of \(A\) independently with probabilities \(p_x\). For \(z\ne0\), the pairs \(\{x,x+z\}\subseteq A\) are disjoint. The probability of losing \(z\) is exactly the product of \(1-p_xp_{x+z}\) over these unordered pairs. The probability of losing zero is the probability that the sample is empty. Restore each missing target with at most two points of \(A\). The expected sample size plus twice the expected number of missing targets bounds the size of some repaired sample. A constant sampling probability yields the displayed inequality. [Exact probabilities](sparse-sumset-witnesses/Green51ThinnedDirectionProbability.lean) · [Weighted extraction](sparse-sumset-witnesses/Green51WeightedSubbasis.lean) · [Uniform bound](sparse-sumset-witnesses/Green51SparseCoverFromCounts.lean)

The half-density application uses the logarithmic multiplicity bound obtained from the Bonami inequality. The near-half application uses the linear popularity criterion built on the Kohlmeyer–Kruer separator and Maxence Faldor’s formalization. Sanders studies subspaces in dense sumsets. Alon and Zamir use the matching formed by a direction in their analysis of binary sumsets. Vu’s work on Waring’s problem gives a thin subbasis inside the positive integer powers. The finite sampling calculation here reuses the independent-set model from the Green 35 notebook. [Affine multiplicity](AFFINE-SUM-MULTIPLICITY.md) · [Linear popularity and source credits](POPULAR-LINEAR-SCALE.md) · [Sanders](https://arxiv.org/abs/1003.5649) · [Alon and Zamir](https://web.math.princeton.edu/~nalon/PDFS/sumsets5.pdf) · [Vu, *On a refinement of Waring’s problem*](https://doi.org/10.1215/S0012-7094-00-10516-9) · [Green 35 sampling law](GREEN-35-SIDON-ROUNDING.md)

Enumeration checked 4,240 exact direction probabilities for constant and nonconstant sampling weights. For every exactly half-density input in dimensions two, three and four, the minimum subset sizes for a hyperplane are respectively two, three and five. This covers 6, 70 and 12,870 inputs.

## Replay

Use the pinned Formal Conjectures Lake checkout. Set `NOTEBOOK` to this notebook root, `TCS` to the TCSlib source root specified in the [affine multiplicity note](AFFINE-SUM-MULTIPLICITY.md), and `OMA` to an Open Math Agents checkout containing the indicated revision.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51SparseSubbasisSize Green51MinimumSubbasisSize
work=$(mktemp -d)
lake env python3 "$NOTEBOOK/research/green/affine-sum-multiplicity/replay-affine-multiplicity" \
  "$TCS" "$work/bonami" --notebook "$NOTEBOOK" --modules Green51HalfDensitySubbasisExponent
```

For the near-half linear statement, assemble Faldor’s pinned source in a temporary notebook snapshot.

```sh
set -e
snapshot=$(mktemp -d)
git -C "$NOTEBOOK" archive HEAD research scripts/replay-research | tar -x -C "$snapshot"
root="$snapshot/research/green"
git -C "$OMA" show '7a091d2bd562d1f7f8fdfe7864507c5781fd5547:proofs/Green51.green_51.one_half.lean' > "$snapshot/oma.lean"
test "$(git hash-object "$snapshot/oma.lean")" = 85f51035da603b9cc99acdefdeeae4d62e48c953
cat "$snapshot/oma.lean" "$root/separators/Green51SeparatorNames.lean.in" > "$root/separators/Green51SeparatorNames.lean"
for source in "$root/popular-linear-scale/"*.lean.in \
  "$root/sparse-sumset-witnesses/"*.lean.in; do
  cp "$source" "${source%.in}"
done
lake env python3 "$snapshot/scripts/replay-research" Green51NearHalfSubbasisExponent
```
