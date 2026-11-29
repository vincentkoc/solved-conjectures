# The popularity scale for bounded-codimension linear subspaces

Write \(r_A(z)=|\{x\in A:x+z\in A\}|\) for the number of ordered representations of \(z\) in the binary cube. Fix \(c\ge0\) and a threshold sequence \(\rho_n\). The following are equivalent.

1. Some fixed \(b\) works for every sufficiently large \(n\) and every \(A\subseteq\mathbb F_2^n\) of density at least \(1/2-c/\sqrt n\). There is a linear subspace \(H\) of codimension at most \(b\) with \(r_A(z)>\rho_n2^n\) for every \(z\in H\).
2. The numbers \(n\rho_n\) are eventually bounded above.

Both quantifiers over inputs are literal. The half-density counterexample exists separately in **every dimension \(n\ge2\)**, so sparsely occurring high thresholds also prevent a uniform guarantee. The necessity argument uses subspaces through zero. [Equivalence](popular-linear-scale/Green51SharpLinearPopularity.lean.in) · [Every-dimension example](popular-linear-scale/Green51HalfDensityAddressBound.lean)

### Constants in the guarantee

For fixed \(a\ge0\), threshold \(\rho_n=a/n\) and density at least \(1/2-c/\sqrt n\), each \(b\ge1\) with
\[
 [72\log(3)(4c^2+2a)]^b < b!
\]
works eventually. For a finite input of density at least \(1/2-\varepsilon\), let \(\eta\ge0\) and \(\varepsilon+\eta\le1/4\). Put \(\delta=72\log(3)(4(\varepsilon+\eta)^2+2\eta)\). The codimension is at most \(1+\lfloor e n\delta\rfloor\). The stronger finite criterion uses \(\delta^b\sum_{j=0}^b\binom nj<1\). [Finite bound](popular-linear-scale/Green51FinitePopularCodimension.lean.in) · [Fixed-coefficient estimate](popular-linear-scale/Green51InverseDimensionPopularity.lean.in)

Kohlmeyer and Kruer proved bounded codimension for the ordinary sumset at this density scale. Their ternary separator and its Fourier lift, formalized by Maxence Faldor, are used here with rarely represented directions. If \(z\) is the zero density of a ternary cube function and \(J\) is the sum over coordinates of the probability of an edge joining opposite signs, its variance on an \(m\)-face is at most \((\sqrt{2m+1}-1)z+J\), with both densities evaluated on that face. A Bernoulli restriction charges the edge error with the retention probability. Averaging the lift over translations gives an edge charge at most \(2m\eta\), so one linear functional vanishes on at most a \(\delta\) fraction of the selected rare directions. The polynomial bound for a minimal obstruction then gives the subspace. Sanders’ Theorem 1.2 treats popular differences at fixed density and gives a dimension proportional to \(n\). The current estimate gives bounded codimension for the specified moving thresholds. [Kohlmeyer–Kruer](https://liamkruer.com/assets/work/conjectures/problems/green-51/paper/proof.pdf) · [Faldor’s formalization](https://github.com/lefttosolve2/open-math-agents/blob/7a091d2bd562d1f7f8fdfe7864507c5781fd5547/proofs/Green51.green_51.one_half.lean) · [Earlier separator estimate](WEIGHTED-CUBE-SEPARATORS.md) · [Sanders](https://combinatorialpress.com/article/ojac/vol5/Sanders1_2010.pdf)

### Why bounded codimension fails

Use \(m=2^s\) data bits, \(s\) address bits and \(t\) spare bits, with \(n=m+s+t\). Keep the vectors whose addressed data bit is zero. This gives density exactly \(1/2\). A subspace of codimension at most \(b\) contains a pure data direction \(v\) with at most \(b\) zero bits. The normalized representation count at that direction is exactly the proportion of its zero data bits divided by two. Choose \(s\) so \(4m>n\). For the same input and every eligible subspace there is consequently some \(z\in H\) with \(n r_A(z)\le 2b\,2^n\). [Readout and exact pair counts](popular-linear-scale/Green51AddressInputs.lean) · [Rank argument](popular-linear-scale/Green51AddressDirections.lean)

Finite enumeration checked the variance inequality for all 6,654 ternary functions in dimensions zero through three and the lifted zero and opposite-edge counts for 16,656 choices of input and directions. Direct address counts covered 11 cubes, 578 pure shifts and all 3,305 linear subspaces in the smaller examples.

### Replay

The address construction uses ordinary notebook sources. In the pinned Formal Conjectures environment, run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51HalfDensityAddressBound`. For the full result, set `NOTEBOOK` and `FC` to the two checkouts, and `OMA` to a checkout containing the pinned solution. The replay below reads the notebook at its checked-out commit.

```sh
set -e
snapshot=$(mktemp -d)
git -C "$NOTEBOOK" archive HEAD research scripts/replay-research | tar -x -C "$snapshot"
root="$snapshot/research/green"
git -C "$OMA" show '7a091d2bd562d1f7f8fdfe7864507c5781fd5547:proofs/Green51.green_51.one_half.lean' > "$snapshot/oma.lean"
test "$(git hash-object "$snapshot/oma.lean")" = 85f51035da603b9cc99acdefdeeae4d62e48c953
cat "$snapshot/oma.lean" "$root/separators/Green51SeparatorNames.lean.in" > "$root/separators/Green51SeparatorNames.lean"
for source in "$root/popular-linear-scale/"*.lean.in; do
  cp "$source" "${source%.in}"
done
(cd "$FC" && lake env python3 "$snapshot/scripts/replay-research" Green51SharpLinearPopularity)
```

The ternary-cube proof uses the identities in the source appendix. Sanders discusses the general positive-density popular-difference problem and Wolf's construction, with the threshold normalized by the square of the density. [Source appendix and license](WEIGHTED-CUBE-SEPARATORS.md) · [Sanders, *Popular difference sets*](https://combinatorialpress.com/article/ojac/vol5/Sanders1_2010.pdf) · [Canonical host](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)
