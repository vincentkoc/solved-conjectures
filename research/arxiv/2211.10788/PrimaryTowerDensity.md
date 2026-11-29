# All prime-power tests at finitely many auxiliary primes

Fix a finite set $S$ of primes. For every $\ell\in S$ test the degrees $\ell,\ell^2,\ldots$ against the two Hosoya diagonals. The primes excluded by at least one test have a relative natural density $\delta(S)$. If $\delta_r(S)$ is the density using only exponents $1\le e\le r$, then for every $r\ge1$,

$$
0\le\delta(S)-\delta_r(S)\le
\sum_{\ell\in S}\frac{2}{\varphi(\ell^{r+1})}.
$$

Each $\delta_r(S)$ is a finite Galois-group proportion. For $S=\{2,3\}$ and $r=10$, the error is at most $1/512+1/59049<0.002$. Every excluded prime misses both diagonals. Their full set of missing prime divisors therefore has lower relative density at least $\delta(S)$ for each finite $S$. All four ordinary prime statements are unconditional. [Ordinary declarations](HosoyaTowerOrdinaryDensity.lean.in) · [Limit and error proof](HosoyaPrimaryTowerDensity.lean)

## The two equations

Write $D_k$ for the parameter-one Dickson polynomial of degree $k$. An exclusion at degree $k$ requires a solution to $D_k(x)=-3$ and no solution to $11D_k(y)=27$ in $\mathbb F_p$. The earlier all-degree criterion proves that this excludes every prime divisor of the upper sequence $U_n=2F_n+F_{n+2}$ and of the lower sequence $2F_{n+2}+F_n$, with $n\ge0$ in each expression. For example, $p=3881$ has respectively 2, 1 and 4 roots of **each** equation at degrees 2, 3 and 4. At degree 8 the source has 8 roots and the target has none. These counts follow by evaluating the Dickson recurrence on the 3881 residues. [Prime-divisor criterion](DicksonPrimeSupport.md) · [Definitions and implication](HosoyaPrimaryTowerBounds.lean) · [Earlier three-test density](QuarticExclusionDensity.md)

For the finite density, use the monic integral source polynomial $D_k(X)+3$. For the target use the Dickson polynomial with parameter 121, shifted by $27\cdot11^{k-1}$. Changing variables to $X=11y$ gives the same target roots away from $p=11$. The derivative identity for Dickson polynomials gives a Bézout certificate for separability in characteristic zero whenever $4a^k-c^2\ne0$. Take the splitting field of the product of all the finite tests. Count the automorphisms that, for at least one degree, fix a source root and fix no target root. Dividing by the group order gives $\delta_r(S)$ even when the individual splitting fields intersect. [Integral models](HosoyaDicksonRootModels.lean) · [Separability certificate](HosoyaDicksonCriticalValues.lean) · [Finite group average](HosoyaFiniteTowerDensity.lean)

For the tail, lift each $x\in\mathbb F_p$ to a nonzero $u$ with $x=u+u^{-1}$. Frobenius sends $u$ to $u$ or $u^{-1}$, so its order divides $L_p=\operatorname{lcm}(p-1,p+1)$. Since $D_k(x)=u^k+u^{-k}$, congruent degrees modulo $L_p$ give identical maps. If $\ell^{r+1}\nmid L_p$, the degree-$\ell^r$ image already equals every later $\ell$-power image. A newly excluded prime must therefore satisfy $p\equiv\pm1\bmod\ell^{r+1}$ for some $\ell\in S$. Each class has relative prime density $1/\varphi(\ell^{r+1})$, giving the bound above. [Trace and image stabilization](HosoyaDicksonTracePeriod.lean) · [Counting the exceptional classes](HosoyaTowerTruncation.lean)

## Scope and replay

DeepMind asks whether infinitely many distinct primes occur as **values** of $U_n$. That question remains open. Moree and Stevenhagen develop primary subgroup tests for the Lagarias sequence, whose tail is $U_n$, and compute the density of its full prime-divisor set under GRH. The formalization here gives simultaneous finite-$S$ Dickson tests with an explicit depth error. A numerical value of $\delta(S)$ requires evaluating its finite group proportions. An unrestricted auxiliary-prime set would also require control as $S$ grows. [Pinned DeepMind question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al., Question 1](https://arxiv.org/abs/2211.10788) · [Moree and Stevenhagen, §§3–4](https://arxiv.org/pdf/math/9912253)

The core declarations are in `Arxiv.«2211.10788».PrimaryObstructions`. The ordinary specialization uses the Tau Ceti degree-one prime ideal theorem and the fixed-progression prime number theorem `WeakPNT_AP`. Both external sources use Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. [Tau Ceti port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [PrimeNumberTheoremAnd pin](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Progression adapter and provenance](../theta-sum/NATURAL-PRIME-MEAN.md)

The independent replay rebuilt and kernel-checked 82 notebook modules. The 283 transitive Formal Conjectures sources matched the pinned commit. All 19 named axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. The 15 external fixed-progression PNT modules also passed exact-name kernel replay. Live searches of DeepMind, Open Math Agents and 15,459 Left to Solve records found no matching tower formalization.

Run the core with the focused [notebook replay](../../README.md#replay), selecting `HosoyaPrimaryTowerDensity`. For the ordinary declarations, set `FC` to the pinned Formal Conjectures checkout, `PORT_LEAN` to the port's `lean` directory, and `PNT_CHECKOUT` to the pinned PrimeNumberTheoremAnd checkout. From the notebook root run the following.

```sh
(cd "$PORT_LEAN" && lake build TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree.NaturalDensity)
(cd "$PNT_CHECKOUT" && lake build PrimeNumberTheoremAnd.Wiener)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
for input in "$snapshot/research/erdos/478/Erdos478NaturalDensity.lean" \
  "$snapshot/research/arxiv/2211.10788/HosoyaTowerOrdinaryDensity.lean"; do
  cp "$input.in" "$input"
done
pnt_path=$(cd "$PNT_CHECKOUT" && lake env printenv LEAN_PATH)
pnt_src=$(cd "$PNT_CHECKOUT" && lake env printenv LEAN_SRC_PATH)
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH:$3"
  export LEAN_SRC_PATH="$1/vendor:$1:$LEAN_SRC_PATH:$4"
  python3 "$2/scripts/replay-research" HosoyaTowerOrdinaryDensity
' sh "$PORT_LEAN" "$snapshot" "$pnt_path" "$pnt_src")
```

Codex assisted with the proofs. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/issues?q=Hosoya) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)
