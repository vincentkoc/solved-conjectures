# Square-difference independence at every dyadic modulus

Let α(n) be the maximum size of a subset of ℤ/(2ⁿ) in which the difference of two distinct elements is never a square residue. The maximum ranges over all subsets, in both directions of every pair. If n = 4q+r with 0 ≤ r < 4, then

| r | 0 | 1 | 2 | 3 |
| --- | ---: | ---: | ---: | ---: |
| α(4q+r) | 6^q | 6^q | 2·6^q | 3·6^q |

For n ≥ 4 an extremal set containing both parities always exists. The largest set contained in one parity class has size 2α(n−2). It attains the unrestricted modular maximum exactly for n ≡ 1 or 2 modulo 4.

## Low digits control the upper bound

Every residue congruent to 1 modulo 8 is an odd square modulo every higher power of two. Hence two occupied low residues cannot be adjacent on the 8-cycle. An independent subset of that cycle either occupies at most three residues or lies in one parity class. In the first case there are at most six low digits modulo 16. Each digit fibre, after removing its low digit, avoids square differences modulo 2ⁿ⁻⁴. In the second case there are at most two digits modulo 4, each with fibre size at most α(n−2). The division step uses the equivalence between a square divisible by four and four times a square at the smaller modulus.

The six digits {0,2,5,8,10,13} avoid square differences modulo 16. Appending them to an extremizer in the higher digits multiplies its size by six and uses both parities. Appending {0,2} modulo four instead attains the one-parity maximum. Direct finite proofs at exponents zero through three and strong induction give the table.

## Integer interval and prior work

Taking least representatives and adding one gives an integer set of size α(n) in [1,2ⁿ] whose difference set avoids the pinned `Green65.IsNonzeroSquare` predicate. The upper bound concerns modular avoidance. A pair of integers can have a nonsquare difference that becomes a square after modular reduction. At N=16^q the integer construction has size 6^q. Ruzsa and Naslund give stronger lower constructions for the unrestricted integer problem. OpenAI proves a power saving in the opposite direction. [Green 65 at the pinned revision](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/65.lean) · [Ruzsa, *Difference sets without squares*](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/sqdiff-ruzsa.pdf) · [Naslund, §5](https://hexagonmath.org/pdf/2610.00151v1) · [OpenAI, *A power saving for square-difference-free sets*](https://github.com/openai/math/tree/main/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026)

Giudici and Olivieri study this undirected Cayley graph, including its square-residue decomposition, diameter and triangle counts. Ruzsa’s squarefree-modulus construction also builds square-difference-free integer sets from low digits. The table above gives the independence number for the particular modulus 2ⁿ. [Giudici and Olivieri, *Quadratic modulo 2ⁿ Cayley graphs*](https://doi.org/10.1016/S0012-365X(99)00229-0)

## Verification

`Green65DyadicParityExtrema.modular_independence` proves the upper bound and attainment on the residue ring. `parity_extremum`, `mixed_maximizer` and `parity_maximizer_iff` give the parity profile on least representatives. `interval_witness` gives the integer sets. The comparison checks the original nonzero-square predicate and all the quantifiers in `Green65.green_65` by definitional equality.

Lean 4.33.1 rebuilt and independently kernel-replayed all eight notebook modules. All 57 named axiom reports use only standard Lean axioms. From the notebook root set `runner="$PWD/scripts/replay-research"` and run `(cd "$FC" && lake env python3 "$runner" Green65DyadicParityExtrema)` in the pinned environment.
