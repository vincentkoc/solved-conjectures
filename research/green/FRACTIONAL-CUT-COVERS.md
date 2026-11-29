# Fractional cut covers for Green 51

Let $A\subseteq\mathbb F_2^n$ have density at least $1/2-\varepsilon$, with $0\le\varepsilon\le1/4$. There is a single probability distribution $\mu$ on binary linear functionals such that
$$
\Pr_{r\sim\mu}[r(d)=0]\le 18\log(3)\,\varepsilon^2\qquad(d\notin A+A).
$$
The same distribution works for every missing direction. A cubelike graph joins $v$ to $v+d$ for each of its generating directions $d$. If $A$ is an independent set, all its generators are missing from $A+A$. The two parts of each parity cut are $r(v)=0$ and $r(v)=1$, so the bound applies to each edge of the graph. [Simultaneous separation](fractional/Green51FractionalCuts.lean.in) · [Independent-set formulation](fractional/Green51CubelikeCuts.lean.in)

The order $\varepsilon^2$ is sharp. For **every** $\varepsilon>0$, take $k=\lceil1/(4\pi\varepsilon^2)\rceil$ and the Hamming ball of radius $k-1$ in dimension $2k$. Its density is at least $1/2-\varepsilon$. For every parity-cut distribution there is a missing direction with error at least
$$
\frac{2\pi\varepsilon^2}{1+6\pi\varepsilon^2}.
$$
Allowing arbitrary vertex bipartitions gives the same optimal worst-edge error. Thus every uniform coefficient $C$ in a bound $C\varepsilon^2$ satisfies $C\ge 2\pi$. The upper coefficient $18\log 3$ is about $19.775$. The optimal coefficient remains open here. [Every positive deficit](fractional/Green51EveryDeficit.lean.in) · [Finite Wallis bound and limiting coefficient](fractional/Green51FractionalCoefficient.lean.in)

## From a weighted list to one distribution

The earlier cube-separator theorem provides a functional for each list of missing directions. Repeat each direction according to its nonnegative integer weight. For a real probability vector $y$, rounding $Ny_d$ down costs at most one unit per direction, uniformly in the functional. Sion’s minimax theorem on the two finite probability simplices then exchanges the quantifiers. Both the minimizing distribution and the edgewise bound are attained. [List theorem and attribution to Kohlmeyer, Kruer and Faldor](WEIGHTED-CUBE-SEPARATORS.md) · [Integer weights](fractional/Green51GameWeights.lean.in) · [Finite minimax and rounding](fractional/Green51CutGame.lean)

## Arbitrary vertex cuts

Write $Q=2^n$ and encode one bipartition by $h:\mathbb F_2^n\to\{-1,1\}$. Assign a functional $r$ the mass
$$
Q^{-2}\left(\sum_v h(v)(-1)^{r(v)}\right)^2.
$$
Fourier inversion gives total mass one. For each fixed $d$, its probability of $r(d)=0$ equals the fraction of starts $v$ for which $h(v)=h(v+d)$. Averaging this identity over a finite ensemble of cuts shows that parity cuts attain every feasible uniform error bound for arbitrary vertex cuts. [Fourier identity](fractional/Green51TranslateCuts.lean.in) · [Equivalence for fractional cut covers](fractional/Green51CutFeasibility.lean.in)

Šámal’s fractional cut covering number $x(G)$ is the minimum total cut weight needed to cover each edge with weight one. On a graph with edges, normalizing the weights gives optimal error $1-1/x(G)$. His Lemma 2.4 gives $x(G)\le\chi_f(G)/2$ for general graphs. On a vertex-transitive graph with independence ratio $1/2-\varepsilon$, this gives error at most $2\varepsilon$. The quadratic estimate above uses the binary Cayley group. [Šámal, definitions and Lemma 2.4](https://dmtcs.episciences.org/articles/2134/download)

## The folded cube

The even-dimensional ball has density $1/2-h_k$ with $h_k=\binom{2k}{k}/(2\cdot4^k)$. Its double omits exactly the $2k+1$ vectors of weights $2k-1$ and $2k$. Each omitted vector is killed by exactly one member of the list of $2k$ coordinate functionals and their sum. Conversely, every parity kernel meets the omissions, so averaging gives error at least $1/(2k+1)$ on some direction. This recovers the corresponding case of Šámal’s Theorem 4.2 for $Q_{2k/(2k-1)}$, for $k\ge1$. The density calculation and the finite Wallis identity give the coefficient obstruction. [Exact optimum](fractional/Green51CubelikeCuts.lean.in) · [Coordinate and parity word](fractional/Green51FoldedCut.lean.in) · [Hamming threshold](Green51CosetThreshold.lean) · [Šámal, Lemma 4.1 and Theorem 4.2](https://dmtcs.episciences.org/articles/2134/download)

## Replay

Use Lean 4.33.1. Set `FC` to the Formal Conjectures checkout at `f606af160664c5a10952e9a957b100a1cd45bbeb` and `OMA` to a checkout containing Faldor’s pinned proof. From the notebook root run

```sh
set -e
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research/green | tar -x -C "$snapshot"
sep="$snapshot/research/green/separators"
frac="$snapshot/research/green/fractional"
git -C "$OMA" show '7a091d2bd562d1f7f8fdfe7864507c5781fd5547:proofs/Green51.green_51.one_half.lean' > "$snapshot/oma.lean"
test "$(git hash-object "$snapshot/oma.lean")" = 85f51035da603b9cc99acdefdeeae4d62e48c953
cat "$snapshot/oma.lean" "$sep/Green51SeparatorNames.lean.in" > "$sep/Green51SeparatorNames.lean"
for name in Variance Spectrum WeightedCut Cover Codimension; do
  cp "$sep/Green51Separator$name.lean.in" "$sep/Green51Separator$name.lean"
done
for file in "$frac"/*.lean.in; do cp "$file" "${file%.in}"; done
(cd "$FC" && lake env python3 "$snapshot/scripts/replay-research" Green51CubelikeCuts)
```

Independent integer checks compared the Fourier formula against all 65,812 vertex cuts in binary dimensions one through four, covering 1,050,696 cut-direction pairs. Direct enumeration checked the folded optimum in every even dimension from two through eighteen.

The independent replay checked 29 modules, including the pinned Green 51 statement and a separate file with eight comparisons. All 22 new declarations and 145 distinct declarations across the replay reported only standard axioms. The 282 resolved Formal Conjectures source files matched the pin.
