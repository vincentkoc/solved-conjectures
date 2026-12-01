# Artin prime frequencies in translated base intervals

Write $P_a(X)=\#\{1\le p\le X:p\in S(a)\}$ for the pinned set of primes at which $a$ has multiplicative order $p-1$. Let $A(X)$ be any integer, let $H(X)$ be a positive integer eventually, and suppose $X\log^2 X/H(X)\to0$. For every $\varepsilon>0$,

$$
\frac1{H(X)}\#\left\{0\le j<H(X):
\left|\frac{P_{A(X)+j}(X)}{\pi(X)}-\mathcal A\right|\ge\varepsilon\right\}\longrightarrow0,\qquad
\mathcal A=\prod_{q\ {\rm prime}}\left(1-\frac1{q(q-1)}\right).
$$

The denominator counts all primes through the inclusive cutoff $X$. The interval may move with $X$ and cross zero. The theorem also gives $\pi(X)^{-1}\sum_{p\le X}\varphi(p-1)/p\to\mathcal A$. Both limits use DeepMind’s literal `ArtinConstant`. The pinned statements about each fixed admissible base and its individual density remain open. [Pinned statements](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean) · [Finite-set comparison](ArtinTranslatedPrimeFrequencies.lean) · [Unconditional limits](ArtinOrdinaryDistributionInput.lean.in)

## Finite variance and the Euler product

The row at $p$ contains exactly $\varphi(p-1)$ residue classes modulo $p$. Write $\mu_p=\varphi(p-1)/p$, $M_X=\sum_{p\le X}\mu_p$ and $V_X=\sum_{p\le X}\mu_p(1-\mu_p)$. A translated large-sieve bound for the centered periodic rows gives

$$
\sum_{0\le j<H}(P_{A+j}(X)-M_X)^2
 \le 2(H+2X^2 h_{X^2})V_X,\qquad h_s=\sum_{j=1}^s\frac1j.
$$

For every sufficiently large $X$, every $A$, $H>0$ and $\varepsilon>0$, the fraction with $|P_{A+j}(X)-M_X|\ge\varepsilon\pi(X)$, multiplied by $\varepsilon^2$, is at most $1/(2\pi(X))+12X\log^2 X/H$. This finite inequality centers at $M_X$. [Original count variance](ArtinOriginalCountVariance.lean) · [Exception bound](ArtinUniformExceptionFraction.lean)

To identify the center, truncate the prime factors of $p-1$ at a fixed $K$. Inclusion-exclusion and prime distribution in the finitely many resulting progressions give the finite Artin product. Above $K$, split the factors at $D=\lfloor X^{1/4}\rfloor$. The medium primes have main-term tail bounded by $\sum_{q>K}1/(q(q-1))\le1/K$, with average progression errors controlled by Bombieri–Vinogradov. Each $p-1\le X$ has at most four distinct prime factors exceeding $D$, giving a pointwise tail at most $4/D$. Taking limits yields the displayed unconditional prime mean. [Prime-factor tail](ArtinShiftedPrimeFactorTail.lean) · [Prime mean](ArtinPrimeMeanLimit.lean)

## Precedent and replay

Average forms of Artin’s conjecture are classical. Klurman, Shparlinski and Teräväinen obtained an almost-all theorem for much shorter initial intervals, improving the range of Stephens. The present formalization gives the displayed uniform translated estimate and identifies its center in the pinned normalization. Jonas Whidden’s Bombieri–Vinogradov theorem supplies the unconditional distribution input at level $1/4$ with log saving two. The adapter checks the inclusive real cutoff, the reduced class $1\bmod d$ and the precise denominator $\varphi(d)$. [Klurman–Shparlinski–Teräväinen](https://arxiv.org/abs/2412.13355) · [Whidden’s pinned theorem](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/Solution.lean) · [Independent external replay](https://github.com/vincentkoc/solved-conjectures/pull/502)

From the pinned Lake environment, run the notebook’s `scripts/replay-research` with `ArtinTranslatedPrimeFrequencies` for the variance, Euler product and transfer under the stated distribution hypothesis. For the unconditional result use the exact external revision above and the same Lean 4.33.1 and mathlib pins. The following commands start in the notebook checkout, with `BV` and `FC` set to the corresponding checkouts.

```sh
(cd "$BV" && lake build Solution)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
module=ArtinOrdinaryDistributionInput
proof="$snapshot/research/wikipedia/artin-primitive-roots/$module.lean"
cp "$proof.in" "$proof"
bv_path=$(cd "$BV" && lake env printenv LEAN_PATH)
bv_src=$(cd "$BV" && lake env printenv LEAN_SRC_PATH)
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$2:$LEAN_SRC_PATH"
  python3 "$3/scripts/replay-research" "$4"
' sh "$bv_path" "$bv_src" "$snapshot" "$module")
```

The independent replay rebuilt three pinned canonical modules, thirteen signed notebook modules and the sixteen Artin modules against the previously kernel-checked 916-module external closure. All 131 embedded reports and the separate compiled-inventory audit of 52 named declarations use only propositional extensionality, classical choice and quotient soundness.
