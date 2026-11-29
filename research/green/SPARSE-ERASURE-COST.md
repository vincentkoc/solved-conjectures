# Sparse sumset witnesses that survive deletions

Let \(A\subseteq\mathbb F_2^n\) have density at least one half. Choose a subset \(C\subseteq A\) and an affine hyperplane \(S\) before an adversary removes up to \(t\) points from \(C\). Write \(K_n(A,t)\) for the least number of points needed to ensure that every remaining sumset contains the same \(S\).

For any sequence of such inputs and any sequence of budgets with \(\log_2(t_n+1)/n\to\alpha<1\),
\[
 \frac{\log_2 K_n(A_n,t_n)}n\ \longrightarrow\ \frac{1+\alpha}{2}.
\]
In particular a budget growing polynomially in the dimension preserves the exponent \(1/2\). The proof also gives a uniform bound for budgets without a limiting exponent. [Exponential budgets](resilient-subbasis/Green51BinaryErasureExponent.lean.in) · [Uniform rate](resilient-subbasis/Green51SparseErasureExponent.lean.in)

Put \(N=2^n\) and \(\ell=\lfloor\log_{16} n\rfloor\). For every sufficiently large \(n\), every eligible \(A\), and every \(t\) satisfying \(8n(2t+1)\le N\ell\), the two finite bounds are
\[
 (2t+2)2^{n-1}\ \le\ K_n(A,t)^2,\qquad
 \ell(K_n(A,t)-1)^2\ \le\ 32n(2t+n+2)N .
\]
For density at least \(1/2-c/\sqrt n\) with \(c\ge0\) fixed, one can choose a **linear** subspace of bounded codimension. Whenever \(n(2t+1)\le N\), a subset satisfying \((|C|-1)^2\le16n(2t+n+2)N\) suffices for the same deletion guarantee. [Half-density window](resilient-subbasis/Green51ResilientWitnessWindow.lean.in) · [Linear witness](resilient-subbasis/Green51ResilientSparseSubspaces.lean.in)

## Why the deletion budget enters under a square root

Suppose each \(z\) in a finite target \(D\) has at least \(s\ge 2t+1\) ordered representations in \(A+A\). After independent sampling with probability \(p\), the chance that \(z\) retains fewer than \(j\) ordered representations is at most \(\exp(j-p^2 r_A(z)/4)\). For \(z\ne0\) the summands come in disjoint pairs. Zero has one diagonal representation per retained point. A first-moment bound chooses a single small sample in which all the requested multiplicities hold. Taking \(j=2t+1\) gives
\[
 s(|C|-1)^2\le16(2t+n+2)|A|^2 .
\]
Each deletion costs at most two ordered representations of any one sum. Conversely, if \(D\) contains a nonzero direction and survives \(t\) deletions, its nonzero directions each need at least \(t+1\) disjoint pairs. The diagonal count also reaches \(2t+2\) when zero belongs to \(D\). Summing the representation counts gives \((2t+2)|D|\le|C|^2\). [Sampling tail](resilient-subbasis/Green51MultiplicitySamplingTail.lean) · [Simultaneous selection](resilient-subbasis/Green51SimultaneousSampling.lean) · [Finite extraction](resilient-subbasis/Green51SparseDeletionCost.lean) · [Lower bound](resilient-subbasis/Green51DeletionWitnessLowerBound.lean)

An independent finite check used the intersection of the actual sumsets over every allowed deletion. It compared 196,869 input and budget pairs through dimension four with the directional representation test. Every one of the 12,870 eight-point inputs in dimension four has minimum size six for one deletion. At two deletions, 1,950 inputs have minimum seven and the remaining 10,920 fail even with the full input.

The sampling model is the finite independent rounding used in the Green 35 notebook. Related work on integer bases includes Vu’s thin subbases in Waring’s problem and Erdős and Nathanson’s partitions of bases with many disjoint representations. Here the target is a common flat for all erasures in a finite binary cube. The half-density multiplicity input uses the Bonami inequality. The linear application uses the Kohlmeyer–Kruer separator and Maxence Faldor’s pinned formalization. [Sparse extraction](SPARSE-SUMSET-WITNESSES.md) · [Multiplicity and Bonami source](AFFINE-SUM-MULTIPLICITY.md) · [Linear popularity and source credits](POPULAR-LINEAR-SCALE.md) · [Vu](https://doi.org/10.1215/S0012-7094-00-10516-9) · [Erdős and Nathanson](https://old.renyi.hu/~p_erdos/1988-25.pdf)

## Replay

From the pinned Formal Conjectures Lake checkout, use the notebook and TCSlib checkouts described in the [affine multiplicity note](AFFINE-SUM-MULTIPLICITY.md).

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51MinimumResilientSubbasis
work=$(mktemp -d)
lake env python3 "$NOTEBOOK/research/green/affine-sum-multiplicity/replay-affine-multiplicity" \
  "$TCS" "$work/bonami" --notebook "$NOTEBOOK" --modules Green51BinaryErasureExponent
```

For the linear bound, use the near-half replay in [Sparse witnesses](SPARSE-SUMSET-WITNESSES.md#replay). In the same snapshot copy `Green51ResilientSparseSubspaces.lean.in` to its Lean source name and replay that module.

```sh
source="$root/resilient-subbasis/Green51ResilientSparseSubspaces.lean.in"
cp "$source" "${source%.in}"
lake env python3 "$snapshot/scripts/replay-research" Green51ResilientSparseSubspaces
```
