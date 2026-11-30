# Invariant weak-star laws on a transitive dual

Let $E$ be a nonzero separable real normed space whose surjective linear isometries act transitively on its unit sphere. Then $E$ is finite dimensional if and only if its continuous dual admits a weak-star Borel probability other than the point mass at zero that is invariant under every pullback $L\mapsto L\circ T$. The theorem assumes no moment bounds and requires no completeness. [Dimension criterion](MazurFiniteDualProbability.lean)

For random continuous linear functionals $Y$, write $M(x)=\int (Yx)^2$. When the coordinate squares are integrable and $M$ is invariant under all surjective linear isometries, transitivity gives $M(x)=c\|x\|^2$. If $c>0$, the parallelogram identity gives an inner product inducing the original norm. For each finite-dimensional subspace $W$, summing over an orthonormal basis gives $c\dim W\le\int\|Y\|^2$ when the latter is integrable. [Invariant covariance](MazurRotationMoments.lean) · [Finite-dimensional trace bound](MazurDualDimensionTrace.lean)

To treat a finite invariant law on an infinite-dimensional dual, truncate each functional at operator norm $R$ by replacing it with zero outside the ball. On a separable primal space the dual norm is measurable for the coordinate sigma-algebra. Truncation preserves invariance. The trace inequality forces each truncated coordinate second moment to vanish. A countable dense subset and continuity then give simultaneous almost-sure vanishing. Letting $R$ range over the positive integers removes the truncation. In finite dimension, condition the Hausdorff measure of dimension $\dim E^*$ on $0<\|L\|<2$. Its pushforward to the weak-star dual is invariant and gives zero mass to the origin. [Truncation](MazurInvariantDualLaws.lean) · [Weak-star formulation](MazurWeakStarRigidity.lean)

The comparison `source_type` checks the literal pinned rotation problem by reflexivity. The conditional `original_of_detecting_moment` realizes the target Hilbert space in the same universe as $E$, on $E$ itself. The existence of a detecting invariant covariance is a hypothesis. The general rotation problem remains open. Randrianantoanina obtained a Hilbert-space conclusion under a distinct geometric hypothesis involving a one-complemented hyperplane. The finite-dimensional canonical case already has a registered proof. [Pinned declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/math.0110202/BanachMazurRotation.lean) · [Randrianantoanina](https://arxiv.org/abs/math/0110202) · [Finite-dimensional proof](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-07-000013)

From the pinned Formal Conjectures Lake environment, with `runner` the path to this notebook’s `scripts/replay-research`, run

```sh
lake env python3 "$runner" MazurFiniteDualProbability
```

Independent replay rebuilt the pinned canonical module and six proof modules. All twelve named axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.
