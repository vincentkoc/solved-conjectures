# Sum-free subsets of dyadic towers

For a finite set \(B\) of positive odd integers, write \(T_B(n)=\{b2^i:b\in B,\ 0\le i<n\}\). Let \(m_B(n)\) be the largest size of a sum-free subset of \(T_B(n)\). Repeated summands are allowed in the forbidden equation \(x+y=z\).

For \(B=\{1,3,5\}\), the exact maximum is \(m_B(0)=0\) and
\[
m_B(4q+r)=5q+c_r,\qquad
(c_1,c_2,c_3,c_4)=(3,3,5,6),\quad 1\le r\le4 .
\]
The tower has \(3n\) distinct elements. Its maximum sum-free proportion tends to \(5/12\). The upper bound covers every subset, and a subset attaining it exists at each height.

## A criterion for half the tower

For every finite odd \(B\), the following are equivalent.

1. For every \(n\), some sum-free subset of \(T_B(n)\) has size at least \(n|B|/2\).
2. One can assign a parity to each \(b\in B\) so that the infinite set of all \(b2^i\) with assigned parity \(i\bmod 2\) is sum-free.

If every parity assignment fails, there is an \(H>0\), depending only on \(B\), such that
\[
2m_B(n)+\lfloor n/H\rfloor\le(n+1)|B|\quad\text{for every }n.
\]
In particular the deficit below half is linear for sufficiently large \(n\).

For a sum-free subset write \(L_i=\{b:b2^i\text{ is selected}\}\). Adjacent \(L_i\) are disjoint because \(x+x=2x\). Equality in the bound \(|L_i|+|L_{i+1}|\le|B|\) forces exact complements. Each failed parity assignment has a Schur triple at finite height. There are finitely many assignments, so their witnesses fit into a common prefix of length \(H\). A run of \(H\) saturated adjacent pairs would contain a scaled copy of such a prefix. Each disjoint block of \(H\) pairs therefore contributes at least one missing position to the sum of adjacent-pair bounds. Conversely, doubling sends the opposite parity choice into the original infinite set. A sum-free parity choice gives two sum-free subsets covering each tower.

## The three-label computation

Divide a Schur triple by its smallest power of two. If the right side is odd, its value is at most five and bounds both left terms. Otherwise the two left exponents must both be zero, and their sum is at most ten. Thus four consecutive layers contain the entire triple. Enumerating the twelve slots gives 23 forbidden masks, including all repeated-summand equations.

A word records one three-bit selection per layer. Its boundary consists of the first three layers, padded with zeroes, giving 512 possible states. Lean proves that avoiding the four-layer masks is equivalent to the literal integer sum-free predicate and that every subset appears as a word. A state score is one plus the largest feasible size, with zero reserved for an unreachable state. The recurrence prepends the lowest layer. It commutes with adding a constant to all positive scores. The packed certificate checks every state at each of the thirteen transitions and gives score vector 13 equal to vector 9 shifted by five on its positive entries. Induction supplies the four-step recurrence, and the computed initial maxima give the formula above.

As a separate check, direct enumeration of 299,593 subsets through height six gives maxima \(0,3,3,5,6,8,8\) and numbers of maximizers \(1,1,6,2,3,1,40\). The three- and four-layer counts of sum-free subsets are 99 and 368.

## Scope and sources

The pinned declaration asks for a diverging additive improvement on \(n/3\) for **every** set of \(n\) positive integers. Benjamin Bedert proved the unrestricted lower bound \(n/3+c\log\log n\). Xiaolu Zhang constructed sets with upper bound \(n/3+O(n/\log n)\). The formula and parity criterion here concern prescribed odd cores and use the same integer sum-free predicate. [Pinned Green 1](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/1.lean) · [Bedert](https://arxiv.org/abs/2502.08624) · [Zhang](https://arxiv.org/abs/2611.31828) · [OMA formalization of the unrestricted result](https://github.com/lefttosolve2/open-math-agents/pull/17052) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/889)

The main Lean declarations are `Green1UnrestrictedTowerMaximum.exact`, `Green1UnrestrictedTowerMaximum.density`, `Green1DyadicPhaseCriterion.half_iff` and `Green1DyadicPhaseCriterion.strict_deficit`.

From the notebook checkout, set `runner="$PWD/scripts/replay-research"` and run `(cd "$FC" && lake env python3 "$runner" Green1UnrestrictedTowerMaximum Green1DyadicPhaseCriterion)` in the pinned Lake environment. The two entry points import all seventeen modules.

## Verification

Lean 4.33.1 rebuilt and independently kernel-replayed all 17 notebook modules. All 121 named declarations reported only standard axioms, matching the development audit. The generated comparison includes the pinned Green 1 quantifiers, the sum-free predicate with repeated summands, the finite optimum and attainment, the limiting ratio and both general statements. Independent receipt SHA-256: `132380414a5056f36b3810f8a3dd469966d55b1708ff044b2f843651ef11f416`.
