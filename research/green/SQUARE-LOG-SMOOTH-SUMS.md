# Sums of two smooth numbers at the square-logarithmic cutoff

Let \(T(N,y)\) be the integers \(2\le n\le N\) expressible as \(n=a+b\) with both summands positive and all their prime factors at most \(y\). For each fixed \(0<c<1/(4e^2)\),
\[
     \frac{|T(N,c(\log N)^2)|}{N}\longrightarrow 0.
\]
More precisely, let \(y=c(\log N)^2\). Whenever \(0\le\gamma<-1-\log(2\sqrt c)\), all sufficiently large \(N\) satisfy
\[
     |T(N,y)|\le N\exp\!\left(-\,\frac{2\gamma\log N}{\log y}\right).
\]
The constant \(1/(4e^2)\) is the endpoint of the displayed optimized first-moment estimate. This argument gives no assertion at equality or above it. The threshold for representing every sufficiently large target remains outside this bound.

The pinned Green 59 asks for every target in the same finite interval at cutoff \(N^\varepsilon\), for each fixed positive \(\varepsilon\). Howe, Huffman, Kohlmeyer and Kruer report a proof of that fixed-exponent result. The estimate here addresses the much smaller square-logarithmic cutoff and counts the represented targets. Both summands retain the pinned positive-integer condition, including the allowed value one. [Pinned Green 59](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/59.lean) · [Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/2611.00787v1) · [Open Math Agents source report](https://github.com/lefttosolve2/open-math-agents/issues/55377)

## Proof

Let \(\Psi(N,y)\) count positive \(y\)-smooth integers up to \(N\). Each represented target comes from a pair of such integers. Rankin's bound at \(s>0\) therefore gives
\[
 |T(N,y)|\le \Psi(N,y)^2\le
 \exp\!\left(2s\log N+2\sum_{p\le y}-\log(1-p^{-s})\right).
\]
The proof reuses the notebook's Rankin estimate. Classical smooth-number asymptotics give the analytic context for this calculation. [Notebook Rankin bound](../wikipedia/grimm/GrimmSmoothRankin.lean) · [de Bruijn, “On the number of positive integers \(\le x\) and free of prime factors \(>y\), II”](https://pure.tue.nl/ws/files/2158712/597534.pdf)

Take \(s=1/2-B/\log y\), with \(B\ge0\) fixed. For \(p\le y\), \(p^{-s}\le e^B/\sqrt p\). Once \(s\ge1/4\), the difference between the logarithmic Euler sum and its linear term costs at most a constant depending on \(B\) times \(1+\log y\). If \(\vartheta(n)\le Kn+C\) on the integers, summation by parts yields
\[
 \sum_{p\le n}\frac{\log p}{\sqrt p}\le 2K\sqrt n+C.
\]
Split the inverse-square-root prime sum at \(y^t\), \(0<t<1\), and use the ordinary prime number theorem to take \(K\) arbitrarily close to one. Letting \(t\) approach one gives a normalized Euler cost at most \(2e^B+o(1)\) in units of \(\sqrt y/\log y\). As \(\sqrt y=\sqrt c\,\log N\), every \(\gamma<B-2e^B\sqrt c\) yields the displayed exponential bound. Taking \(B=-\log(2\sqrt c)\) gives the stated range.

The core theorem accepts any upper slope for \(\vartheta\), with an arbitrary finite additive error. Mathlib's elementary Chebyshev estimate supplies slope \(\log 4\) and proves the same density conclusion for \(c<1/(4(e\log4)^2)\). The supplemental specialization supplies slope one from the ordinary prime number theorem. [Prime Number Theorem and, pinned Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean)

## Replay

The core declarations are `Green59TwoSummandCount.rankin`, `Green59BinaryDensityThreshold.rate` and `Green59BinaryDensityThreshold.density`. From the notebook root set `runner="$PWD/scripts/replay-research"`, then run `(cd "$FC" && lake env python3 "$runner" Green59BinaryDensityThreshold)` in the documented pinned environment. For the sharp coefficient, compile the [supplemental module](Green59UnconditionalSmoothDensity.lean.in) under the name `Green59UnconditionalSmoothDensity.lean` in the same environment, with the replayed core objects and pinned PNT+ objects on the Lean search path. `critical_density` and `optimized_rate` discharge the prime-counting input. The PNT+ source pin is `55270df807213fc3584523d09e0311d7dc073ff5`, with LeanArchitect `0f5bc0209ae02a7fb0cfe7d113d4094542cee221`. The independent notebook run recompiled and kernel-replayed seven new modules, including the specialization, and the two signed notebook inputs. The generated host comparison checked all 30 new named declarations and six input declarations. The source inventory covered 283 pinned upstream files and 1,415 object components. All 15 external PNT+/Architect sources matched their published blobs and passed kernel replay. The six PNT+ modules were also rebuilt and replayed with their pinned package options, reusing the nine verified Architect inputs. The external `WeakPNT` report and all notebook reports used axioms among `propext`, `Classical.choice` and `Quot.sound`. The independent notebook replay has SHA-256 `b74cb3023fca86755e27e5b6673f3e6cecbd8c87508de9b91c1bbca4a35dc08d`.