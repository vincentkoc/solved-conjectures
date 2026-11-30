# The least admissible offset for paired Cunningham prefixes

For \(k>0\), start a first-kind prefix at \(x+h\) and a second-kind prefix at \(x\), using the first \(k\) terms on each side. Write \(H(k)\) for the least \(h\ge0\) for which no prime divides the paired product at every positive integer seed. The same fixed divisor is obtained over prime seeds beyond any threshold. Write \(\theta_2(k)=\sum_{2<q\le k,\ \mathrm{ord}_q(2)=q-1}\log q\), summing over primes. Then unconditionally
\[
\log(H(k)+2)=\log 2+\theta_2(k)+o(k).
\]
Under the pinned Hooley hypothesis for 2, \(\log(H(k)+2)/k\) tends to the same positive constant as the relative density of primes with primitive root 2. The unconditional theorem controls the error without assuming that this density exists. [Growth rate](CunninghamOffsetGrowthRate.lean) · [Hooley specialization](CunninghamOffsetHooleyGrowth.lean.in) · [Fixed divisor at every offset](OffsetPrefixFixedDivisor.md)

## Explicit bounds

Put \(W=1+\lfloor(2k)^{3/4}\rfloor\), \(B=k+2W\), and let \(C(y)\) be twice the product of the odd primes through \(y\) with primitive root 2. Then \(C(k+1)\mid H(k)+2\) and \(H(k)+2\le C(B)\). In particular,
\[
0\le \log(H(k)+2)-\log C(k)\le 2W\log B.
\]
The lower divisibility holds at every admissible offset. For an upper witness take \(h=C(B)-2\). Primes with a full period \(q-1\le k\) impose the lower congruences. The only further possible odd prime obstructions lie in the short interval \(k+1<q<B\). [Transition band](CunninghamOffsetConductorBand.lean) · [Least offset and explicit witness](CunninghamLeastAdmissibleOffset.lean) · [Logarithmic bounds](CunninghamOffsetLogBounds.lean)

## A finite-plane calculation

In the plane over \(\mathbb F_q\), an incidence-free set of points \(S\) and nonvertical lines \(\mathcal L\) satisfies \(|S||\mathcal L|\le q^3\). The proof counts the lines through a point and the common lines through two distinct points, then uses Cauchy–Schwarz. With \(S=A^2\), \(A\subset\mathbb F_q^\times\), the lines \(y=(-a/c)x+t/c\) for \((a,c)\in A^2\) are distinct for \(t\ne0\). If \(|A|^4>q^3\), an incidence writes \(t=ab+cd\) with all four factors in \(A\). This is the finite-field point–line incidence estimate used in Vinh's sum-product argument. [Point counts](CunninghamPrimePlaneLines.lean) · [Second moment](CunninghamEmptyLineBound.lean) · [Two-product representation](CunninghamProductPairCoverage.lean) · [Vinh](https://arxiv.org/abs/0711.4427)

At a primitive prime take \(A=\{2^j:0\le j<L\}\) with successive powers of two. If \(L^4>q^3\) and \(k+2L\le q\), the residues \(2ab\) and \(2cd\) lie outside the forbidden prefix. Applying the representation to \(t=(h+2)/2\) gives a surviving seed at every offset with \(q\nmid h+2\). If \(q\mid h+2\) the two multiplicative coordinates can both be zero. Nonprimitive primes already admit a survivor at every length. [Canonical prefix congruences and incidence bound](CunninghamOffsetIncidenceSurvivor.lean)

The result determines the scale of local admissibility at a variable offset. The existence of infinitely many prime chains of each prescribed exact length for either sign remains open. [Jones](https://arxiv.org/abs/1104.1579) · [Pinned chain definitions](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Pinned Hooley hypothesis](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean)

## Replay

An independent modular computation covered all 76,606 tested prefix lengths at the 102 odd primitive-root primes through 1,700. The incidence bound certified every offset at 49,060 lengths, including 10,890 with \(q\le2k\). At primes below 40 the calculation checked the complementary sumsets against direct evaluation of both recurrences at every seed and offset.

The unconditional proofs use the pinned Formal Conjectures environment. The Hooley specialization also uses the pinned arithmetic-distribution port. [Port revision](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [Primitive-prime density adapter](CunninghamHooleyArtinDensity.lean.in)

~~~sh
(cd "$PORT_LEAN" && lake build SimultaneousPrimitiveRoots.Artin.FormalConjectures)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
for name in CunninghamOffsetHooleyGrowth CunninghamHooleyArtinDensity; do
  file="$snapshot/research/arxiv/1104.1579/$name.lean"
  cp "$file.in" "$file"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"
  export LEAN_SRC_PATH="$1/vendor:$1/ported:$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" CunninghamOffsetHooleyGrowth
' sh "$PORT_LEAN" "$snapshot")
~~~

Lean 4.33.1 rebuilt and independently kernel-replayed 45 notebook modules. All 44 named declarations were audited. The 148 axiom reports used at most `propext`, `Classical.choice` and `Quot.sound`, with three axiom-free reports. All 286 recursively compiler-resolved Formal Conjectures sources, including the umbrella imports, matched the pin. The Hooley specialization used 520 verified external source and object receipts.

The live Jones file matched its pinned blob. Among 26,868 records in the Left to Solve index, the Cunningham entries concerned the integer chains, their reductions and separate OEIS sequences. Searches of open and closed DeepMind and Open Math Agents issues and PRs found no matching least-offset estimate. The earlier personal result gives the fixed divisor for each specified offset. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Canonical statements](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Fixed divisor at a specified offset](https://github.com/vincentkoc/solved-conjectures/pull/905)

Codex assisted with the formalization.