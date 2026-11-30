# Gaps between Erdős–Moser solution bases

Suppose $1^k+\cdots+(m-1)^k=m^k$ and $1^l+\cdots+(n-1)^l=n^l$ with $m<n$. Beyond an absolute threshold the two solutions satisfy
$$
185\,\gcd(k,l)\,m<n.
$$
More generally, put $C=(25/12)\log 2-3(\log 2)^2$. For every fixed $B>C$, sufficiently large solution bases satisfy $\gcd(k,l)m<2Bn$. Each sufficiently large closed interval $[X,185X]$ therefore contains at most one solution base with a positive exponent. The number of such bases up to any $X$ is at most $M+\lfloor\log_{185}X\rfloor+1$ for an absolute $M$ (with the natural-number logarithm at zero). The declarations are `ErdosMoser.DyadicCounts.gcd_gap`, `asymptotic_gap`, `interval_count` and `logarithmic_count`. [Multiplicative gap](ErdosMoserMultiplicativeGap.lean.in) · [Original solution count](ErdosMoserSolutionCounts.lean.in)

The [pinned conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/ErdosMoser.lean) asserts that the only positive solution is $(k,m)=(1,3)$. The gap and count leave this open. The theorem `original_type` checks the literal upstream type, and all solution hypotheses use the upstream `ErdosMoser.powerSum`. [Canonical comparison](ErdosMoserApproximationWidth.lean)

## Source of the approximation

Gallot, Moree and Zudilin proved the second-order expansion and the $O(\log X)$ solution count in Theorem 1 and Corollary 2. Their Corollary 1 identifies $2k/(2m-3)$ as a convergent of $\log 2$. The later two-sided continued-fraction criterion gives sharper explicit control of the coefficient. Rick Manelius's OMA proof formalizes the convergent criterion using two endpoint evaluations of the normalized sum. The estimate here varies the exponent between those endpoints, using the same finite geometric-sum inequalities. [Gallot–Moree–Zudilin](https://doi.org/10.1090/S0025-5718-2010-02439-1) · [Two-sided criterion](https://arxiv.org/abs/2611.28637) · [OMA proof](https://github.com/lefttosolve2/open-math-agents/pull/19289)

For every original solution with $m>10^9$, put $b_m=m((m-3/2)\log 2-k)$. The endpoint evaluations give $0<b_m<1/359$. The uniform geometric-sum bounds yield $m|b_m-C|\le1500$. For the rational slope $r_m=2k/(2m-3)$ this gives
$$
m\,|(\log 2-r_m)m^2-C|\le1503.
$$
The bounds apply without assuming that the displayed rational is reduced. [Geometric estimate template](ErdosMoserUniformGeometric.lean.in) · [Second coefficient](ErdosMoserSecondCoefficient.lean.in) · [Rational slope](ErdosMoserRationalError.lean.in)

## From the approximation to gaps

If $r_m=r_n$, the positive coefficient $C$ and the two error bounds give $n-m\le3{,}006{,}000$. For $m<n$ their common value equals $(l-k)/(n-m)$ and lies in $[0,\log 2)$. The numerator is at most the denominator. These fractions therefore form a fixed finite set strictly below $\log 2$, while the original solution slopes approach $\log 2$ from below. It follows that all sufficiently large distinct bases have distinct slopes. [Width lemma](ErdosMoserApproximationWidth.lean) · [Coincident fractions](ErdosMoserSlopeUniqueness.lean.in)

For distinct slopes the nonzero integer $l(2m-3)-k(2n-3)$ is divisible by $\gcd(k,l)$. It equals $b_m(2n-3)/m-b_n(2m-3)/n$. When both coefficients are below $B$, each of these positive terms is less than $2Bn/m$. Taking $B=1/370>C$ proves the stated integer gap. Sending each large solution base to its integer logarithm base 185 gives the count. [Determinant](ErdosMoserDeterminantGap.lean.in)

## Replay

An independent Lean 4.33.1 replay rebuilt the canonical host and twelve proof modules. All 35 named axiom reports used only `propext`, `Classical.choice` and `Quot.sound`, including 19 reports for local results. Use the pinned Formal Conjectures Lake environment. The preparation script checks SHA-256 `25a230908452e081cb24885e73a2933af4f05e5bad61c6d02563290c2a16dca8` for the immutable OMA source. It extracts the helper namespace, replaces the unrelated problem import with the canonical Erdős–Moser import and instantiates the marked proof fragments in the geometric estimate. The 16 imported helper declarations have individual axiom reports. The remaining supplemental files are complete Lean sources. [Source generator](prepare-gmz.py) · [Pinned OMA file](https://github.com/lefttosolve2/open-math-agents/blob/2d806dbd912e482f2b9e350a38257bc9993bea45/proofs/ErdosMoser.erdos_moser_conjecture.R1.H2.R2.H1.lean)

With `FC`, `OMA` and `NOTEBOOK` pointing to the respective checkouts, the following commands run the notebook's checker on the full result.

```sh
set -eu
stage=$(mktemp -d)
topic="$NOTEBOOK/research/wikipedia/erdos-moser"
mkdir -p "$stage/scripts" "$stage/research"
git -C "$OMA" show '2d806dbd912e482f2b9e350a38257bc9993bea45:proofs/ErdosMoser.erdos_moser_conjecture.R1.H2.R2.H1.lean' > "$stage/oma-source.lean"
python3 "$topic/prepare-gmz.py" "$stage/oma-source.lean" "$stage/research"
cp "$NOTEBOOK/scripts/replay-research" "$stage/scripts/"
cp "$topic/ErdosMoserApproximationWidth.lean" "$stage/research/"
for source in "$topic"/*.lean.in; do
  name=$(basename "$source" .in)
  case "$name" in
    ErdosMoserUniformGeometric.lean) continue ;;
  esac
  cp "$source" "$stage/research/$name"
done
(cd "$FC" && lake env python3 "$stage/scripts/replay-research" ErdosMoserSolutionCounts)
```
