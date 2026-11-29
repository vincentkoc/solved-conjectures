# Prime theta sums in reduced classes

Fix a natural slope \(k\), real exponents \(0<\theta<1/2\), \(v<1\) and \(A>0\), and write \(Q=\lfloor X^\theta\rfloor\). For every sufficiently large integer \(X\), all but \(O_{\theta,v,A,k}(Q/(\log X)^A)\) moduli \(q\le Q\) have the following property. **Every reduced class** \(a\bmod q\) contains at least
\[
  \frac{\pi(X)}{4\varphi(q)}
\]
primes \(X^v<p\le X\) with \(p\equiv a\pmod q\) and \(S(p)>kp\). The Lean statement also allows \(\theta\le0\). It uses the integer \(S\) in the pinned DeepMind problem. [Window population](ThetaPrimeWindowPopulation.lean) · [Unconditional declarations](ThetaUnconditionalPrimeWindows.lean.in) · [Pinned theta sum](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

The same unconditional specialization gives a window measured in the individual modulus. Fix \(t>2\), \(u<t\), and \(A>0\). Outside \(O_{k,t,u,A}(Q/(\log Q)^A)\) moduli up to \(Q\), every reduced class contains a prime \(q^u<p\le q^t\) with \(S(p)>kp\). A separate declaration gives the same window for a prime with \(\lvert S(p)/p-\frac12\log p\rvert<B(1+\log\log p)^2\) for an absolute \(B>0\). The all-real estimate retains the supremum over reduced classes, the inclusive floor cutoff, and every endpoint \(x\ge3\) from the ordinary distribution theorem. The paper's positivity question for each odd prime remains open. [Original polynomial-window transfer](https://github.com/vincentkoc/solved-conjectures/pull/440) · [Paper](https://arxiv.org/abs/2501.03234) · [Existing DeepMind reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589)

## Counting after the lower cutoff

The earlier transfer supplies at least \(\pi(X)/(2\varphi(q))\) selected primes up to \(X\) in each reduced class of a good modulus. When \(8q\le\pi(X)\) and \(8y\le\pi(X)\), the number of integers in one such class at most \(y\) is bounded by \(\lfloor\pi(X)/8\rfloor/q+1\le\pi(X)/(4\varphi(q))\). Subtraction leaves the claimed population above \(y\). Both hypotheses hold uniformly for \(q\le X^\theta\) and \(y=X^v\). [Finite removal bound](ThetaPrimeWindowPopulation.lean) · [Earlier class count](ThetaPrimeClassCoverage.lean)

## External proof and reproducibility

The external Bombieri–Vinogradov proof is due to its authors. Its public entry point proves the exact proposition used by the theta transfer. The equality of the two propositions is proved by reflexivity. The external proof supplies the sole ordinary distribution premise in the preceding estimates. Maynard's separate every-modulus counting hypothesis from the earlier note remains outside this specialization. [External theorem](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/Solution.lean) · [Counting definitions](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/BombieriVinogradov/Definitions/PrimeCounting.lean) · [Independent dependency audit](https://github.com/vincentkoc/solved-conjectures/pull/502)

Both new modules and the pinned canonical theta module passed fresh independent kernel replay. All nine new axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The 132 previously replayed notebook input hashes matched the landing base, and every external source matched the published 916-module manifest.

The transitive external source manifest contains 916 modules and has SHA-256 digest `1f6008b734783d61bde69b225e18054bbb22891dda6e1d7d965a99a44b5d7146`. The notebook and external proof use Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The notebook inputs come from the theta-only replay of the progression result. [External manifest](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/lake-manifest.json)

For a full reproduction, set `FC` and `BV` to the pinned Formal Conjectures and built external checkouts. From the notebook root run the following in a shell with the pinned Lean toolchain. The specialization uses the notebook's optional external-source convention. [Notebook replay](../../README.md#replay)

```sh
snapshot=$(mktemp -d)
git archive HEAD research scripts/replay-research | tar -x -C "$snapshot"
module=ThetaUnconditionalPrimeWindows
proof="$snapshot/research/arxiv/theta-sum/$module.lean"
cp "$proof.in" "$proof"
bv_path=$(cd "$BV" && lake env printenv LEAN_PATH)
bv_src=$(cd "$BV" && lake env printenv LEAN_SRC_PATH)
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$2:$LEAN_SRC_PATH"
  python3 "$3/scripts/replay-research" "$4"
' sh "$bv_path" "$bv_src" "$snapshot" "$module")
```

Codex assisted with the population estimate and Lean specialization.
