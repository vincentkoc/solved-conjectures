# Popular sums on a hyperplane below half density

Let \(r_A(z)=|\{x\in A:x+z\in A\}|\) for \(A\subseteq\mathbb F_2^n\). If \(|A|/2^n\ge1/2-\varepsilon\) and \(\varepsilon,\eta\ge0\), the finite condition
\[
 2\sqrt{2n+3}\,(\varepsilon+\eta)+2(n+1)\eta<1
\]
guarantees a linear subspace of codimension at most one on which every \(r_A(z)>\eta 2^n\). In particular, if \(\sqrt n\,\varepsilon_n\to c\) and \(n\eta_n\to a\), the same conclusion holds eventually whenever \(2\sqrt2\,c+2a<1\). [Finite theorem](near-half-hyperplanes/Green51NoisyCircuitCost.lean.in) · [Limiting bounds](near-half-hyperplanes/Green51NearHalfPopularHyperplane.lean.in)

For any nonnegative \(\varepsilon_n=o(n^{-1/2})\), the supremum of all coefficients \(a\) for which one can guarantee \(r_A(z)>a\,2^n/n\) throughout such a subspace is exactly \(1/2\). Attainment depends on the loss. At \(\varepsilon_n=0\) the strict inequality holds with \(a=1/2\). For the explicit sequence
\[
 \varepsilon_n=\frac{\lfloor\log_2 n\rfloor+5}{4n},\qquad n\ge1,
\]
the guaranteeing coefficients are exactly \(a<1/2\). Sanders obtained hyperplane containment in the ordinary sumset for density \(1/2-o(n^{-1/2})\); the estimates here count the ordered representations on one hyperplane. [Supremum](near-half-hyperplanes/Green51StableHyperplaneConstant.lean.in) · [Logarithmic loss](near-half-hyperplanes/Green51LogarithmicDensityEndpoint.lean.in) · [Exact half-density bound](POPULAR-HYPERPLANE-LOGARITHM.md) · [Sanders, *Green's sumset problem at density one half*](https://arxiv.org/abs/1003.5649)

For the sufficient condition, take a shortest odd zero-sum circuit of rare directions when no hyperplane avoids them. The twisted ternary lift associated to these directions has zero mean. The variance estimate charges equal zero values and oppositely signed edges, giving the displayed inequality with the circuit length in place of \(n+1\). The dimension bounds that length by \(n+1\). [Centered lift](near-half-hyperplanes/Green51CenteredTernaryLifts.lean.in) · [Ternary variance proof and attribution](POPULAR-LINEAR-SCALE.md)

For the obstruction take \(m=2^s\) data bits, one spare bit, and \(s\) address bits, so \(n=m+1+s\). Keep every vector whose addressed bit and spare bit are both zero. In each address slice also keep \(k=\lfloor2^n/(4n)\rfloor\) vectors with addressed bit zero and spare bit one. Every candidate subspace contains a pure data direction with at most one zero among its \(m+1\) coordinates. Only the address naming that zero can contribute an ordered pair. There the spare bit changes, so one end of the pair must be among the \(k\) retained vectors. Thus \(r_A(z)\le2k\). Exact cardinalities give the asserted density for arbitrarily large \(n\). [Product count](near-half-hyperplanes/Green51ThinnedAddressProducts.lean) · [Finite examples](near-half-hyperplanes/Green51ThinnedAddressEndpoints.lean)

Integer enumeration checked the finite tradeoff on all 65,812 subsets in dimensions one through four. Nine independently selected inputs in dimensions four, seven and twelve passed 12,720 checks over the linear functionals.

### Replay

The obstruction through `Green51ThinnedAddressEndpoints` uses ordinary notebook sources. For the combined theorem set `FC`, `NOTEBOOK` and `OMA` as in the [pinned source appendix](WEIGHTED-CUBE-SEPARATORS.md).

```sh
set -e
snapshot=$(mktemp -d)
git -C "$NOTEBOOK" archive HEAD research scripts/replay-research | tar -x -C "$snapshot"
root="$snapshot/research/green"
git -C "$OMA" show '7a091d2bd562d1f7f8fdfe7864507c5781fd5547:proofs/Green51.green_51.one_half.lean' > "$snapshot/oma.lean"
test "$(git hash-object "$snapshot/oma.lean")" = 85f51035da603b9cc99acdefdeeae4d62e48c953
cat "$snapshot/oma.lean" "$root/separators/Green51SeparatorNames.lean.in" > "$root/separators/Green51SeparatorNames.lean"
for source in "$root/popular-linear-scale/"*.lean.in "$root/near-half-hyperplanes/"*.lean.in; do
  cp "$source" "${source%.in}"
done
(cd "$FC" && lake env python3 "$snapshot/scripts/replay-research" Green51LogarithmicDensityEndpoint)
```
