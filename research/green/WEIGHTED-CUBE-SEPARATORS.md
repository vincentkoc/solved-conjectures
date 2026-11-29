# Weighted cube separators for Green 51

For every $A\subseteq\mathbb F_2^n$ of density at least $1/2-\varepsilon$, with $0\le\varepsilon\le1/4$, the sumset $A+A$ contains a linear subspace of codimension at most
$$
1+\lfloor 18e\log(3)\,n\varepsilon^2\rfloor.
$$
Kohlmeyer and Kruer proved the bound $1+256e\,n\varepsilon^2$ in Theorem 1.1, settling Sanders’ bounded-codimension question. Here the coefficient multiplying $e$ is $18\log 3\approx19.775$. [Finite subspace theorem](separators/Green51SeparatorCodimension.lean.in) · [Kohlmeyer and Kruer, Theorem 1.1](https://liamkruer.com/assets/work/conjectures/problems/green-51/paper/proof.pdf) · [Sanders, Question 5.1](https://arxiv.org/abs/1003.5649)

There is a stronger bound for each fixed density coefficient. If $c>0$, $k\ge1$ and $(18\log(3)c^2)^k<k!$, then every sufficiently large $n$ and every set of density at least $1/2-c/\sqrt n$ give a **linear subspace of codimension at most $k$**. This gives $k=12$ at $c=1/2$ and $k=51$ at $c=1$. The ceilings displayed in Kohlmeyer and Kruer’s Corollary 1.2 give 175 and 697, respectively. The optimal codimension for every $c$ remains open. [Fixed-coefficient proof](separators/Green51SeparatorCodimension.lean.in) · [Earlier exact codimension-two interval](PRIVATE-STAR-DEFICITS.md)

## The separator estimate

A function $u$ on the Boolean cube takes values in $\{-1,0,1\}$ and changes by at most one across each edge. Write $z$ for the fraction of its zeros. If it depends on at most $m$ coordinates, then
$$
\operatorname{Var}(u)\le (\sqrt{2m+1}-1)z.
$$
To pass from $m-1$ to $m$, split at one coordinate. The two child means differ by at most $2z$, so the child variance bound gives $\operatorname{Var}(u)\le (\sqrt{2m-1}-1)z+z^2$. The nonzero mass also gives $\operatorname{Var}(u)\le1-z$. Their minimum implies the displayed estimate from $(\sqrt{2m+1}-\sqrt{2m-1})\sqrt{2m+1}\ge1$. [Variance proof](separators/Green51SeparatorVariance.lean.in)

Suppose the Walsh coefficients at degrees below $s$ vanish. Apply the variance bound on random coordinate faces with retention probability $p$. The face identity of Kohlmeyer and Kruer, Parseval and the concavity of the square root give
$$
(1-z)(1-(1-p)^s)\le z(\sqrt{1+2mp}-1).
$$
For $s>0$ take $p=1-3^{-1/s}$, so $ps\le\log 3$. Squaring gives $4+4z-8z^2\le18mpz^2$. The left side is at least four for $0\le z\le1/2$. Thus some nonzero coefficient has degree at most $(9\log(3)/2)mz^2$. [Face and spectrum proof](separators/Green51SeparatorSpectrum.lean.in) · [Scalar estimates](separators/Green51SeparatorEstimates.lean)

## Lists of missing directions

For **any nonempty list** $d_1,\ldots,d_m$ of directions outside $A+A$, there is a binary linear functional $r$ with
$$
|\{i:r(d_i)=0\}|\le18\log(3)\,\varepsilon^2m.
$$
The labels may repeat, so this includes arbitrary nonnegative integer multiplicities and, after scaling, rational weights. Kohlmeyer and Kruer’s cube lift applies to the list. On a suitable translate its zero mass is at most $2\varepsilon$. A nonzero Walsh coefficient identifies a functional on the original space whose zero positions are exactly its support in the coordinate index set. The formalized lift accepts any bound for the first nonzero degree. [List theorem](separators/Green51SeparatorWeightedCut.lean.in)

With $\delta=18\log(3)\varepsilon^2$, each additional functional leaves at most a $\delta$ fraction of the remaining directions. Kohlmeyer and Kruer’s polynomial argument bounds a minimal obstruction to covering by $k$ functionals by $\sum_{j=0}^k\binom nj$. Hence $\delta^k\sum_{j=0}^k\binom nj<1$ suffices for a common kernel in $A+A$. Keeping the leading binomial term gives the factorial criterion. [Finite covering theorem](separators/Green51SeparatorCover.lean.in)

## Sources and replay

The Lean proof reuses Maxence Faldor’s formalization of the cube identities, Fourier inversion and polynomial obstruction. The source appendix exports those declarations from the verified original file. The face induction and the lift retain attributed portions of that proof. The notebook supplies the new estimates, their application to lists and the finite and fixed-coefficient bounds. [Faldor’s original source](https://github.com/maxencefaldor/formal-conjectures/blob/0866dc3e290daac563bf732977abd9281f387220/Solution.lean) · [Pinned Open Math Agents proof](https://github.com/lefttosolve2/open-math-agents/blob/7a091d2bd562d1f7f8fdfe7864507c5781fd5547/proofs/Green51.green_51.one_half.lean) · [Source appendix](separators/Green51SeparatorNames.lean.in) · [Source license](separators/LICENSE-OMA.txt) · [Pinned Green 51 statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

From the notebook root, set `FC` to the pinned Formal Conjectures checkout and `OMA` to a checkout containing the indicated commit. Run the following with Lean 4.33.1.

```sh
set -e
snapshot=$(mktemp -d)
topic="$snapshot/research/green/separators"
mkdir -p "$snapshot/scripts" "$topic"
cp scripts/replay-research "$snapshot/scripts/"
src=research/green/separators
cp "$src/Green51SeparatorEstimates.lean" "$topic/"
for name in Variance Spectrum WeightedCut Cover Codimension; do
  cp "$src/Green51Separator$name.lean.in" "$topic/Green51Separator$name.lean"
done
git -C "$OMA" show '7a091d2bd562d1f7f8fdfe7864507c5781fd5547:proofs/Green51.green_51.one_half.lean' > "$snapshot/oma.lean"
test "$(git hash-object "$snapshot/oma.lean")" = 85f51035da603b9cc99acdefdeeae4d62e48c953
cat "$snapshot/oma.lean" "$src/Green51SeparatorNames.lean.in" > "$topic/Green51SeparatorNames.lean"
(cd "$FC" && lake env python3 "$snapshot/scripts/replay-research" Green51SeparatorCodimension)
```

Lean 4.33.1 independently kernel-replayed the seven source modules, the pinned Green 51 module and a separate module with eight comparisons against the literal host statement and numerical bounds. All 23 new public declarations and 41 external declarations had standard axiom reports. The 282 transitive Formal Conjectures sources matched the pin.

Independent enumeration checked all 65,104 sets of density at least one quarter in binary dimensions one through four, and 4,184 weighted cut tests on their distinct missing sets and densities.
