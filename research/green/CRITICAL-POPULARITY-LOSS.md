# Density loss at the strict hyperplane popularity threshold

Let \(r_A(z)=|\{x\in A:z+x\in A\}|\). Write \(\delta_n\) for the least value of \(1/2-|A|/2^n\) among sets \(A\subseteq\mathbb F_2^n\) for which every linear subspace of codimension at most one contains some \(z\) with \(2nr_A(z)\le2^n\). This is an attained minimum. Put \(s_n=\lfloor\log_2 n\rfloor/n^{3/2}\). For every \(0\le c<1/(5\sqrt2)\) and \(C>2/\sqrt{2\pi}\), all sufficiently large \(n\) satisfy
\[
                 c\,s_n < \delta_n \le C\,s_n.
\]
On the subsequence \(n=4^j\), the upper bound holds for every \(C>1/\sqrt{2\pi}\). The optimal constants and the existence of a limiting normalized threshold remain open. [Extremal threshold](critical-popularity-loss/Green51CriticalDensityWindow.lean.in) · [Uniform constructions](MIXED-HAMMING-ADDRESSES.md)

The positive bound has a finite form. Let \(n\ge9\), \(0\le8n\varepsilon\le1\), and \(5n\sqrt{2n+3}\,\varepsilon+3<\lfloor\log_2 n\rfloor\). Every input of density at least \(1/2-\varepsilon\) has a linear subspace of codimension at most one on which every direction has strictly more than \(2^n/(2n)\) ordered representations. This threshold resolves a second-order question at the sharp leading coefficient for half-density inputs. The unrestricted Green 51 value remains open. [Finite guarantee](critical-popularity-loss/Green51CriticalCircuitDeficit.lean.in) · [Near-half leading coefficient](NEAR-HALF-HYPERPLANES.md)

If no such hyperplane exists, the directions with too few representations contain an odd circuit. Split the cube into cosets of its span. In each section choose a direction with the fewest equal-colour edges. The Fourier bound for the direction with the most such edges and a ternary variance estimate control the signed density deficit of the section. Summing works even when individual sections exceed half density. This forces the circuit length \(g\) to satisfy \(n-g\le5n\sqrt{2n+3}\,\varepsilon\). On the other hand its span has \(2^t\) cosets, with \(g+t=n+1\). Summing the dominant-direction estimate shows that \(n\le4\cdot 2^t\), yielding the logarithmic lower bound on \(n-g\). [Section inequality](critical-popularity-loss/Green51LocalBiasInequality.lean.in) · [Coset capacity](critical-popularity-loss/Green51CircuitSectionMass.lean) · [Summed bound](critical-popularity-loss/Green51SummedCircuitBias.lean.in)

The proof uses the ternary cube argument of Kohlmeyer and Kruer, formalized by Maxence Faldor in the pinned proof of the one-half host statement, and the notebook's individual edge charges. Sanders proved ordinary sumset containment near half density. Wolf and Sanders studied popular difference sets at thresholds proportional to the squared density. Here the threshold moves with dimension and the subspace has codimension at most one. [Source and attribution](WEIGHTED-CUBE-SEPARATORS.md) · [Sanders on sumset containment](https://arxiv.org/abs/1003.5649) · [Wolf's example and Sanders's bounds](https://combinatorialpress.com/article/ojac/vol5/Sanders1_2010.pdf)

All 65,552 sections of the two- and four-dimensional binary cubes passed an independent integer check on the spanning circuit of the coordinate vectors and their sum. This includes 26,338 sections with density greater than one half.

### Replay

Set `FC`, `NOTEBOOK` and `OMA` as in the pinned source appendix. Materialize the attributed supplemental sources in a disposable snapshot and run the notebook checker.

```sh
set -e
snapshot=$(mktemp -d)
git -C "$NOTEBOOK" archive HEAD research scripts/replay-research | tar -x -C "$snapshot"
root="$snapshot/research/green"
git -C "$OMA" show '7a091d2bd562d1f7f8fdfe7864507c5781fd5547:proofs/Green51.green_51.one_half.lean' > "$snapshot/oma.lean"
test "$(git hash-object "$snapshot/oma.lean")" = 85f51035da603b9cc99acdefdeeae4d62e48c953
cat "$snapshot/oma.lean" "$root/separators/Green51SeparatorNames.lean.in" > "$root/separators/Green51SeparatorNames.lean"
for source in "$root/popular-linear-scale/"*.lean.in "$root/near-half-hyperplanes/"*.lean.in "$root/critical-popularity-loss/"*.lean.in; do
  cp "$source" "${source%.in}"
done
(cd "$FC" && lake env python3 "$snapshot/scripts/replay-research" Green51CriticalDensityWindow)
```
