# Counting crystals and exceptional decompositions

Let $C(N)$ count distinct crystals $n\le N$ under the original component predicate. Let $E(N)$ count those with two different unordered pairs of components. For $N\ge1$,
$$
\left|C(N)-(N/4)^{1/3}\right|\le (A+3)N^{1/4},\qquad
E(N)\le A N^{1/4},\qquad A=52+2(20/\log 2+1).
$$
For $N\ge35$ the failure proportion $E(N)/C(N)$ is at most $8A N^{-1/12}$. Thus component uniqueness holds with density one **among crystals**. The universal assertion remains open. The declarations are `CrystalFrequency.crystal_asymptotic_error`, `relative_rate` and `density_one_uniqueness` in namespace `Arxiv.«1601.03081»`. The type comparison `source_uniqueness` identifies the literal upstream uniqueness target by reflexivity. [Pinned DeepMind statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1601.03081/UniqueCrystalComponents.lean)

Write the components in increasing order as $2x-1,2y-1$. Their equation becomes $(x+y-1)^2=qxy$. Vieta descent places each solution for $q\ge4$ on a row beginning at $(1,q)$. The next pair gives the strictly increasing cubic family $(2u+5)(2u^2+8u+7)$, with $u=q-3$. Every member is a crystal. Products up to $N$ outside the cubic description belong to a finite cover of size at most
$$
50+(\lfloor N^{1/4}\rfloor+1)+(\lfloor N^{1/5}\rfloor+1)(\lfloor\log_2 N\rfloor+1).
$$
The three terms cover the bounded small-$q$ solutions, the square row for $q=4$, and all deeper rows for $q\ge5$. Outside that cover strict increase of the cubic determines the component pair. The same cover bounds the error in counting the crystals themselves.

Abrate, Barbero, Cerruti and Murru describe the quadratic curves and recurrence in §3. Javi’s earlier OMA reduction already separates the cubic, parabolic and sparse rows and records an integral-point hypothesis for controlling collisions. The present count allows all collisions in the cover and uses no elliptic integral-point input. [Original paper](https://arxiv.org/abs/1601.03081) · [Earlier OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/13391)

From the pinned Formal Conjectures Lake environment, with `runner` the path to this notebook’s `scripts/replay-research`, run

```sh
lake env python3 "$runner" CrystalMultiplicityDensity
```

The independent replay rebuilt the pinned module and six notebook modules. Its twenty named axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.
