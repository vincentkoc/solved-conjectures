# Joint Gaussian fluctuations of prime factors on Cunningham orbits

Fix a height $H$ and distinct pairs $(b_j,i_j)$ with $1\le i_j\le H$, where $b_j$ selects one of the two Cunningham recurrences. Choose a prime $p$ uniformly from the primes at most $X$. At each selected site let $W_j(p)$ count either all distinct prime divisors of its value or only the divisors private to that site. A private divisor divides neither $p$ nor any other positive site of either orbit through height $H$.

Write $L=\log\log X$. The empirical law of the vector

$$
\left(\frac{W_j(p)-L}{\sqrt L}\right)_j
$$

converges weakly to the standard Gaussian measure on the finite Euclidean coordinate space. In particular, distinct sites have independent standard normal limits, including when they belong to different recurrences or use different counting rules. `CunninghamChain.OrbitMoments.prime_sites_joint_gaussian` is unconditional. The result concerns fixed finite families. [Unconditional theorem](CunninghamPrimeSitesJointGaussian.lean.in) · [Empirical probability measure and weak convergence](CunninghamPrimeJointGaussian.lean)

For instance, take the first positive site of each recurrence. The pair of factor counts of $2p+1$ and $2p-1$, centered and scaled as above, tends to two independent standard normals. The fixed-height fluctuation theorem complements the notebook’s first-order result through heights $o(\log\log X)$. Jones asks for infinitely many prime prefixes of each exact positive length, including a nonprime next term. Those infinitude statements remain open. [Earlier normal order](PrimeOrbitFactorOrder.md) · [Canonical recurrences, predicates and conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

## Proof

1. Above $2(2^H)^2$, each selected site has one unit root modulo a prime $q$, and two distinct sites have distinct roots. For a fixed moment order $k$, truncate at $y=\lfloor X^{1/h}\rfloor$ with $h\ge4(k+1)$. The height of each orbit value bounds the number of discarded large factors. The difference between the truncated mean and $L$ stays bounded. [Divisibility and truncation](CunninghamMomentOrbitSites.lean) · [Uniform comparison at every prime seed](CunninghamPrimeProjectionApproximation.lean)
2. Sample one independent uniform unit modulo each retained $q$. When indices in a moment refer to the same prime, their tests use the same unit. Grouping ordered tuples by their squarefree modulus controls the multiplicity of each progression error. Bombieri–Vinogradov then gives an $o(1)$ difference of centered projection moments on the prime sample and the product model, even before dividing by $L^{k/2}$. [CRT intersections](CunninghamJointMomentResidues.lean) · [Multiplicity bound](CunninghamMomentTupleModuli.lean) · [Moment transfer](CunninghamPrimeMomentTransfer.lean)
3. Put $u_q=1/(q-1)$. For real coefficients $a_j$, the exact local variance is $u_q\sum_j a_j^2-u_q^2(\sum_j a_j)^2$. The sum of the second terms is bounded at fixed $a$. Hence total variance divided by $L$ tends to $\sum_j a_j^2$. A product estimate for the characteristic function gives the Gaussian limit for the independent model. [Variance formula](CunninghamSiteModelVariance.lean) · [Variance limit](CunninghamProjectionVarianceLimit.lean) · [Gaussian comparison](CunninghamSiteModelGaussianLimit.lean)
4. To return to prime seeds, fix an even Taylor order $2K$ and choose a cutoff for that order. Exponential moments of the normalized independent sum give a remainder bounded by $C(a)4^{-K}$ for sufficiently large $X$. The constant is independent of $K$. First let $X$ grow and then let $K$ grow. The bounded per-seed truncation error vanishes after division by $\sqrt L$. Mathlib’s Lévy continuity theorem converts the resulting characteristic functions into weak convergence. [Remainder bound](CunninghamProductEvenRemainder.lean) · [Prime-sample characteristic functions](CunninghamPrimeJointCharacteristic.lean) · [Lévy continuity](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/LevyConvergence.lean)

Halberstam studied additive functions on polynomial values at primes. Granville and Soundararajan give a moment method for sieved sequences. Ford gives a quantitative model for prime factors of shifted primes. Here the contribution is a Lean proof for the joint law of the marked Cunningham sites with either counting rule. [Halberstam](https://doi.org/10.1112/jlms/s1-31.1.14) · [Granville and Soundararajan](https://dms.umontreal.ca/~andrew/PDF/ErdosKac.pdf) · [Ford](https://www.ford126.web.illinois.edu/wwwpapers/Kubiliusshift.pdf)

## Checks and replay

An independent finite calculation checked six sites for each of the 5,133 primes through 50,000. Direct factorization agreed with the unit-root test at all 36 prime moduli between the determinant cutoff and 331. Every omitted nonprivate divisor was below the cutoff. For moduli 131 and 137, the multisets of projected scores from the product model and from all 17,680 reduced CRT classes agreed exactly. Their common variance was the rational number 16650979/15629120.

Use Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb`. Set `FC` to the Formal Conjectures checkout, `BV` to Jonas Whidden’s Bombieri–Vinogradov checkout at `7a1748306e026825ed6a5555516cc2f28989b2ac`, and `EK` to HeRunming’s Erdős–Kac source at `60a2004452b6610ea69302b31bf66bd8365ff60e`. The two external inputs are the ordinary prime-counting theorem and the global imaginary-exponential Taylor estimate `ek_exp_taylor`. The latter uses the same hash-checked port as the notebook’s earlier Hosoya proof. [BV source](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/Solution.lean) · [BV dependency pins](PrescribedTerminalPrimes.md#scope-and-replay) · [Taylor source](https://github.com/HeRunming/erdos-kac-lean/blob/60a2004452b6610ea69302b31bf66bd8365ff60e/ErdosKac/Proof.lean) · [Compatibility edits](../2211.10788/replay-hosoya-erdos-kac)

From the notebook root run

```sh
(cd "$BV" && lake build Solution)
snapshot=$(mktemp -d)
git archive HEAD research scripts/replay-research | tar -x -C "$snapshot"
module=CunninghamPrimeSitesJointGaussian
proof="$snapshot/research/arxiv/1104.1579/$module.lean"
cp "$proof.in" "$proof"
mkdir -p "$snapshot/taylor/ErdosKac"
python3 - "$snapshot" "$EK/ErdosKac/Proof.lean" <<'PY'
from pathlib import Path
import runpy, sys
snapshot, original = map(Path, sys.argv[1:])
port = runpy.run_path(str(snapshot / "research/arxiv/2211.10788/replay-hosoya-erdos-kac"))["port"]
(snapshot / "taylor/ErdosKac/Proof.lean").write_bytes(port(original))
PY
bv_path=$(cd "$BV" && lake env printenv LEAN_PATH)
bv_src=$(cd "$BV" && lake env printenv LEAN_SRC_PATH)
(cd "$FC" && lake env sh -ec '
  (cd "$1/taylor" && lean -o ErdosKac/Proof.olean ErdosKac/Proof.lean)
  export LEAN_PATH="$1/taylor:$2:$LEAN_PATH" LEAN_SRC_PATH="$1/taylor:$3:$LEAN_SRC_PATH"
  python3 "$1/scripts/replay-research" "$4"
' sh "$snapshot" "$bv_path" "$bv_src" "$module")
```

A fresh source build and sequential independent kernel replay covered 45 notebook modules plus an audit module naming all 76 new public theorems. All 171 named axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. Lean’s recursively resolved imports matched 284 Formal Conjectures source blobs, including both top-level umbrella files. The 916 Bombieri–Vinogradov sources matched the previously kernel-replayed dependency closure. The hash-checked external Taylor proof was freshly compiled and kernel-replayed.

The pinned and live DeepMind declarations had the same source blob. Searches of the DeepMind and OMA issues and PRs found no matching joint law. The LTS solved feed contained three exact-length Cunningham reductions among 21,250 records. The personal notebook’s related entries establish first-order prime-factor counts and a bounded mean for factors shared with Hosoya values. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [OMA](https://github.com/lefttosolve2/open-math-agents) · [LTS](https://lefttosolve.com/api/solved?source=deepmind) · [Earlier prime-factor theorem](https://github.com/vincentkoc/solved-conjectures/pull/662) · [Hosoya overlap](https://github.com/vincentkoc/solved-conjectures/pull/666)

Codex assisted with the formalization.
