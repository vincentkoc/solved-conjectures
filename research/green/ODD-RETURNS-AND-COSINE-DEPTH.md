# Shallow cosine sums force odd signed relations

Let A be a nonempty set of n positive integers, and put f(θ) = ∑_{a∈A} cos(aθ). Write W_m for the number of ordered words of length m in the signed letters ±a whose sum as integers is zero. Positions may repeat a frequency, and each sign choice counts separately.

If W_(2r+1) = 0 for 1 ≤ r ≤ n, some angle satisfies

\[
 f(\theta)\le -\tfrac12\sqrt{(r+1)(n+1-r)}.
\]

At the other extreme, suppose 0 < u ≤ 1/2 and f(θ) ≥ −u√(2n)/2 at every angle. For every odd m ≥ 3,

\[
 W_m\ge \frac{(2n)^{m/2}}{4u^{m-2}}.
\]

Thus along any family with negative depth o(√n), the normalized number W_m/n^(m/2) diverges for every fixed odd m ≥ 3. The finite inequalities apply to the cosine sum in the literal Erdős 510 declaration, to which Green 81 points. Zhang’s project gives a formal counterexample to the unrestricted square-root statement. Bedert proves an unrestricted polynomial lower bound on negative depth. [Pinned Erdős 510](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/510.lean) · [Green 81](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/81.lean) · [Counterexample project](https://github.com/shengtongz/chowla-cosine-counterexample/tree/23b05e1a1668ee82b595de99a9e870db95adb927) · [Open Math Agents’ port and literal disproof](https://github.com/lefttosolve2/open-math-agents/pull/3502) · [Bedert, *Polynomial bounds for the Chowla Cosine Problem*](https://arxiv.org/abs/2509.05260)

## The finite certificates

On any equally spaced grid of N > m max(A) angles, the mean of (2f)^m equals W_m. Orthogonality selects zero total frequency modulo N. The strict size bound makes this equality hold over the integers. For nonnegative weights w_a, weight each signed word by the product of its letter weights. Every ordering of both signs of r distinct letters returns. Writing e_r(w²) for the rth elementary symmetric function of the squared weights, the weighted even return count is at least (2r)! e_r(w²). If the top odd count vanishes, there is a grid angle with negative weighted cosine sum whose doubled magnitude has 2rth power at least this quantity, provided the total weight is positive.

Indeed, if X ≥ −b on the grid and has mean zero, then (X−b)(X^(2r)−b^(2r)) ≥ 0. Averaging yields b E[X^(2r)] ≤ b^(2r+1)+E[X^(2r+1)]. For unit weights the elementary symmetric function becomes the binomial coefficient. This argument permits arbitrary additional even relations.

For distinct positive frequencies the variance of X = 2∑ w_a cos(aθ) is v = 2∑ w_a². If X ≥ −b at every angle, b > 0, the weighted return count obeys

\[
  (v+b^2) W_m + v b^m \ge\ b^2(v/b)^m
  \qquad(m\text{ odd}).
\]

The scalar inequality is attained by the centered law on −b and v/b for v ≥ 0. This is the classical two-moment lower extremal law for functions with nonnegative third derivative. A direct proof weights the original law by (X+b)/b and applies Jensen to the secant of the odd monomial from −b. The secant is an integral of convex even powers, including at the endpoint. Sharpness here refers to the scalar law. Substitution of b = u√(2n) gives the stated return-count estimate. [Courtois, Denuit and Van Bellegem on the continuous 3-convex minimal distribution](https://sites.uclouvain.be/IAP-Stat-Phase-V-VI/ISBApub/Actu/2004-11-WP-Courtois_Denuit_VanBellegem.pdf)

## Verification

`Erdos510OddRelationCounts.angle_of_no_return` gives the angle for the original finite set. `Erdos510OddRelationDepth.factorial_depth` gives the weighted bound on an explicit grid. `Erdos510ShallowCosineReturns.sharp_count` and `abundant` give the two inverse bounds.

Lean 4.33.1 rebuilt and independently kernel-replayed all 13 modules. All 52 named axiom reports used only standard Lean axioms. A separate comparison checked the host’s strict inequality, eventual quantifier, positive frequencies and square-root normalization against its pinned declaration. From the notebook root set `runner="$PWD/scripts/replay-research"` and run `(cd "$FC" && lake env python3 "$runner" Erdos510ShallowCosineReturns)`.
