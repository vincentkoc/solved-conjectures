# Square-root comparison with logarithmic square-class rank

Fix an integer $k\ge0$. There is one polynomial-time Turing-machine Boolean function that agrees with the pinned two-sided square-root sum comparison on the following inputs. For the two lists $a,b$, let $L$ be the bit length of their pair in the pinned encoding. Suppose the concatenated input has a sublist $d_1,\ldots,d_r$ of positive integers with these properties.

- For every input radicand $n$, some sublist of the generators has product $F$ such that $nF$ is an integer square.
- $2^r\le (L+1)^k$.

The machine receives only the two lists. It returns the exact comparison, including equality, zeros, repeated radicands and unequal list lengths. The first condition says that the generators span the square classes of all positive input radicands. Zero satisfies the displayed square test with an empty sublist. A logarithmic number of generators suffices for each fixed $k$. The unrestricted polynomial-time question remains open. [Pinned two-sided problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/SquareRootSum.lean)

## Separation and integer precision

Write $S(a)=\sum_{n\in a}\sqrt n$. The proof first bounds every nonzero integer expression $x$ in the radical tower. If its expansion has absolute coefficient bound $H\ge1$ after allowing all sign choices, then
$$
 1\le |x|H^{2^r-1}.
$$
More precisely, an integer coefficient $z$ has bound $|z|$, and a representation $x=u+\sqrt d\,v$ with bounds $A,B$ has bound $A+\sqrt d\,B$. Products and sums respect these bounds. At the induction step the norm $u^2-dv^2$ has bound $H^2$. When it is nonzero, apply the previous stage to the norm and use $|u-\sqrt d\,v|\le H$. If the norm vanishes but $x$ is nonzero, then $x=2u$ and the preceding stage applies to $u$. The argument works for dependent generators.

Let $D=\prod_i d_i$. For a sublist with product $F$ satisfying $nF=t^2$, one has $D\sqrt n=(D/F)t\sqrt F$. Thus $D(S(a)-S(b))$ has an integral tower representation. Take $M=1+\sum_{n\in a}n+\sum_{n\in b}n$. For a nonzero difference the resulting bound is
$$
 1\le |S(a)-S(b)|\,D(DM)^{2^r-1}.
$$
The actual pair encoding bounds both $D$ and $M$ by $2^L$.

Set $s=(|a|+|b|+1)2^{(L+1)^{k+2}}$. With $T_s(a)=\sum_{n\in a}\lfloor\sqrt{s^2n}\rfloor$, the test is $T_s(a)\le T_s(b)+|b|$. If $S(a)\le S(b)$ this follows from the two integer enclosures. In the opposite direction the separation bound makes $s(S(a)-S(b))\ge |a|+|b|+1$. This strict margin forces the test to return false. The proof uses the original inequality on sums of real square roots and the source's binary encoding on both lists.

Qi Cheng gave separation bounds in terms of multiplicative generators and identified the polynomial-time regime for logarithmically many generators. The calculation above treats an explicit square-class generating sublist and clears denominators. Eisenbrand, Haeberle and Singer give a different improvement using the subspace theorem. [Cheng, Theorem 1](https://arxiv.org/abs/cs/0603002) · [Eisenbrand, Haeberle and Singer](https://doi.org/10.4230/LIPIcs.SoCG.2024.54)

## The published machine

The parent Open Math Agents reduction by desenyon uses fixed-precision comparisons, separating out the remaining near-equality case on radicands congruent to one modulo eight. Its H4 assertion includes precisely the upper-error comparison used here. The published proof by nijv implements it in the pinned Turing-machine model. The notebook supplies the quantitative condition under which that test is exact on arbitrary residues. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/292) · [H4 proof](https://github.com/lefttosolve2/open-math-agents/pull/6723)

The six notebook modules conclude with `PolyTime.RadicalSeparation.machine_correct`. The following separately replayed bridge gives the unconditional polynomial-time promise theorem. `SquareRootPublishedH4` names the unchanged public H4 file for this replay. Its only project import is `OMAReductions.R_PolyTime_isPolyTime_squareRootSumTwoSided_R1`. The SHA-256 digests of the reduction and H4 files are `cb02672bf8797144ec99cf32dd0d6dcd3f3a5a6c8f18749fffdd175809c5d5bd` and `6ff710bfefe55ea6ddffb34bbc4e71457c6ee8c2e50ca18d53e0e247ab702fa5`. [Reduction source](https://github.com/nijv/open-math-agents/blob/4b74303bcbffb6ebe6c0b44f1e0f1d1c2de69be3/reductions/PolyTime.isPolyTime_squareRootSumTwoSided.R1.lean) · [H4 source](https://github.com/nijv/open-math-agents/blob/4b74303bcbffb6ebe6c0b44f1e0f1d1c2de69be3/proofs/PolyTime.isPolyTime_squareRootSumTwoSided.R1.H4.lean)

```lean
import SquareRootSpanPromise
import SquareRootPublishedH4

namespace PolyTime.RadicalSeparation.PublishedMachine
open ComplexityTheory

theorem test_polytime (k : ℕ) : IsPolyTime (machineTest k) := (OMA.solution (k+1)).2

theorem two_sided (k : ℕ) :
    ∃ f : List ℕ × List ℕ → Bool, IsPolyTime f ∧ ∀ a b,
      rankPromise k a b → f (a,b) = PolyTime.squareRootSumTwoSided a b :=
  ⟨machineTest k, test_polytime k, machine_correct k⟩

#print axioms OMA.solution
#print axioms PolyTime.RadicalSeparation.PublishedMachine.test_polytime
#print axioms PolyTime.RadicalSeparation.PublishedMachine.two_sided
end PolyTime.RadicalSeparation.PublishedMachine
```

Run the notebook closure from the notebook root with `FC` set to the pinned Formal Conjectures project.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" SquareRootSpanPromise)
```

For the bridge, compile the two linked sources under their stated module names and then the exact fenced file against the notebook closure in the same Lean 4.33.1 environment. The independent build uses the canonical source at `f606af160664c5a10952e9a957b100a1cd45bbeb`.

The independent replay checked ten named modules, including the pinned source, both published modules and the exact bridge above. All 38 fully qualified axiom reports used a subset of `propext`, `Classical.choice` and `Quot.sound`.
