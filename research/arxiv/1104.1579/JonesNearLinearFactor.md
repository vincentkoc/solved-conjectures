# A near-linear lower bound for the even-constant Jones factor

Write $P_{t,j}=2(2^t+1)/3+X+\cdots+X^j$, with $t\ge3$ odd. Its unique monic irreducible factor with even constant term has degree $d$. For every integer $H\ge1$,
$$
 t\ge2(512H^2)^2,\qquad j\ge256H^2(t+1)
 \quad\Longrightarrow\quad H(t+1)\le(H+1)d .
$$
For example, $H=9$ gives $d\ge0.9(t+1)$ under the displayed hypotheses. More generally, if $t\to\infty$ and $j/(t+1)\to\infty$, the lower limit of $d/(t+1)$ is at least one. The threshold and slope are explicit and the proof allows every odd parameter. [Effective degree bound](CunninghamJonesNearLinearFactor.lean) · [Earlier half-degree estimate](JonesEvenConstantFactor.md)

## Auxiliary points and the discriminant

Let $z_1,\dots,z_d$ be all complex roots of the even-constant factor $A$, and put $R=\max_i|z_i|$. The defining equation of $P_{t,j}$ gives $1<|z_i|$ and $R^j\le2^{t+1}$. Divisibility of $A(-2)$ by $2^{t+1}$ and nonvanishing for $j>t$ give $2^{t+1}\le|A(-2)|$. [Root annulus and evaluation](CunninghamJonesDiscriminantAnnulus.lean) · [Dyadic valuation](CunninghamJonesExactDyadicValue.lean)

Fix $k\ge1$, and take $u$ through the $k$th roots of unity. Adjoin the $k$ points $y=-1/2+u/4$ to the roots of $A$. The product of mutual distances between the $z_i$ is at least one because its square is the absolute value of their nonzero integral discriminant. The same argument applies to the $u$. Scaling their differences gives the lower bound $4^{-k^2}$ for the product of distances among the $y$. For each $z_i$ the cross product equals $|(z_i+1/2)^k-4^{-k}|$. Since $|z_i|>1$, we have $|z_i+1/2|\ge1/2$ and $|z_i+2|\le2|z_i+1/2|$. Consequently $|z_i+2|^k$ is bounded above by $2^{k+1}$ times that cross product. [Integral discriminant](CunninghamJonesIntegralSeparation.lean) · [Interior circle](CunninghamJonesInteriorCircle.lean) · [Root enumeration](CunninghamJonesSimpleRootLists.lean)

Set $N=d+k$. In the determinant expansion for all $N$ points, a factor from a $z_i$ row has absolute value at most $R^N$ and each auxiliary row contributes at most one. There are $N!$ terms. Combining both sides yields
$$
 |A(-2)|^k\le 2^{(k+1)d}4^{k^2}N!R^{Nd}.
$$
Raising to the $j$th power removes $R$. With $L=\lfloor\log_2 N\rfloor+1$, the resulting integer inequality is
$$
 jk(t+1)\le jkd+j(d+2k^2+NL)+(t+1)Nd .
$$
The degree bound follows on taking $k=\lfloor d/(16H)\rfloor$ and applying the earlier inequality $t+1<2d$. The integer inequality also permits other choices of $k$. [Determinant estimate](CunninghamJonesAuxiliaryVandermonde.lean) · [Combined evaluation](CunninghamJonesAuxiliaryEvaluation.lean) · [Power comparison](CunninghamJonesDiscriminantPowers.lean) · [Explicit scale](CunninghamJonesDiscriminantScale.lean)

## Scope

Jones's Conjecture 4.1 asks for irreducibility outside a single degree. The estimate controls one distinguished factor and permits a nonconstant cofactor. The two canonical DeepMind declarations concern infinitude of prime natural seeds for each exact integer chain length. Both remain open. Quantitative equidistribution gives a related general approach to algebraic roots near the unit circle. The proof here uses an elementary finite determinant. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned integer-chain declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Favre and Rivera-Letelier](https://arxiv.org/abs/math/0407471)

## Verification

An independent integer-polynomial calculation factored 92 Jones polynomials at odd parameters $3\le t\le17$ and degrees $t<j\le32$ with $j-t$ odd. For $k=1,2,3,5,8$ it computed the exact resultant of the even-constant factor and $(4X+2)^k-1$. All 460 cross-product bounds and integer degree certificates held.

Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` rebuilt 18 proof modules and a separate named-audit module from frozen sources. All 19 modules passed independent kernel replay. The 63 axiom reports covered all 16 new named declarations and used only `propext`, `Classical.choice` and `Quot.sound`. All 282 compiler-resolved Formal Conjectures sources, including umbrella modules, matched `f606af160664c5a10952e9a957b100a1cd45bbeb`.

The pinned and live DeepMind declarations shared blob `8382591fd9ff1deabdb3cede17fc00dfcb2e73e3`. Searches of open and closed DeepMind and Open Math Agents issues and pull requests found the integer statement work and no matching near-linear polynomial factor bound. The three Cunningham entries among 24,410 Left to Solve records concern integer prime seeds. [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

From the notebook root, set FC to the pinned Formal Conjectures checkout. [Replay environment](../../README.md#replay)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesNearLinearFactor)
~~~

Codex assisted with the formalization.
