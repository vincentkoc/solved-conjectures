# What logarithmic ordered representation counts force

Let \(A\subseteq\mathbb N\), including the possibility \(0\in A\), and let \(r_A(n)\) count ordered pairs in \(A^2\) with sum \(n\). Suppose \(r_A(n)/\log n\to c\ne0\). Then \(c>0\), and
\[
  \frac{|A\cap[0,N]|}{\sqrt{N\log N}}\longrightarrow 2\sqrt{c/\pi}.
\]
For every \(\varepsilon>0\) there is an integer \(B\) such that for all \(N\ge B\) and all complex \(w\) with \(|w|=1\) and \(N|1-w|\ge B\),
\[
  \left|\sum_{\substack{a<n\le b\\ n\in A}} w^n\right|
     \le \varepsilon\sqrt{N\log N}\qquad(0\le a\le b\le N).
\]
The same cutoff \(B\) works for every interval and frequency. The prefix estimate also includes \(n=0\). In particular this gives cancellation along every sequence of frequencies satisfying \(N|1-w_N|\to\infty\), even when both endpoints vary with \(N\). The existence of a set satisfying the initial representation law remains open. [Pinned Erdős 66](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/66.lean) · [All intervals and frequencies](Erdos66SubintervalCancellation.lean) · [Witness consequences](Erdos66RepresentationWitness.lean)

## From ordered sums to Fourier cancellation

Set \(S_A(z)=\sum_{n\in A}z^n\). Its square on the open unit disc is \(\sum_n r_A(n)z^n\). For each fixed \(K>0\), uniformly where \((1-|z|)^{-1}\le KN\), the representation law gives
\[
 S_A(z)^2=\frac{c\log N}{1-z}+o(N\log N).
\]
The proof bounds the geometric average of \(|\log n-\log N|\) explicitly and absorbs the finitely many small coefficients. At \(z=e^{-t/N}\), \(S_A\) is real and nonnegative. At complex arguments, the proof uses the identity \(|S_A(z)^2|=|S_A(z)|^2\). For \(t>0\), the radial limit after division by \(\sqrt{N\log N}\) is \(\sqrt{c/t}\). The corresponding twisted limit at \(e^{-t/N}w_N\) is zero whenever \(N|1-w_N|\to\infty\). [Ordered Cauchy product](Erdos66AbelSquareIdentity.lean) · [Uniform disc estimate](Erdos66UniformDiscLaw.lean) · [Moving frequencies](Erdos66MovingCharacters.lean)

The radial counting formula follows the classical Hardy–Littlewood–Karamata Tauberian argument. For the signed Fourier sums, put \(u=e^{-n/N}\) and sandwich the cutoff \(n\le N\) between two functions \(uP(u)\). Each such probe is a finite linear combination of exponential tests. Substituting \(u=e^{-s^2}\) gives the limiting integral of each radial probe, since \(\int_0^\infty e^{-t s^2}\,ds=\sqrt{\pi/t}/2\). The integral of the cutoff is one. The difference of the two positive radial bounds controls the absolute error of every unit twist. To handle all prefixes \(m\le N\), use their counting estimate when \(m/N\) is small. For the other prefixes, \(m|1-w|\) is large enough for uniform cancellation. Subtracting two prefixes gives the interval estimate. [Karamata’s Tauberian theorem](https://geodesic.mathdoc.fr/item/JRAM_1931__164_149745/) · [Polynomial sandwich](Erdos66GaussianCutoffSandwich.lean) · [Sharp cutoff](Erdos66HardCutoffProfile.lean)

## Earlier work and verification

Erdős and Sárközy studied fluctuations of ordered representation counts about a regular comparison function. Táfula constructs sets with prescribed regularly varying representation counts in the superlogarithmic regime and gives a heuristic at logarithmic growth. The OMA reductions study a fractional model and the discrepancy needed to round it. Here the radial count and interval estimate follow from the limiting law for an actual set. [Erdős–Sárközy, Part II](https://users.renyi.hu/~p_erdos/1986-12.pdf) · [Táfula](https://arxiv.org/abs/2405.01530) · [OMA discrepancy reduction](https://github.com/lefttosolve2/open-math-agents/pull/8931) · [OMA fractional model](https://github.com/lefttosolve2/open-math-agents/pull/10702)

Lean 4.33.1 rebuilt all 16 notebook modules against the original pin and independently replayed each compiled object. The 79 named axiom reports matched the development audit, with axioms drawn from `propext`, `Classical.choice` and `Quot.sound`. The comparison checks the upstream declaration type, the ordered antidiagonal count, the inclusive prefix and the interval quantifiers. From the notebook root set `runner="$PWD/scripts/replay-research"` and run `(cd "$FC" && lake env python3 "$runner" Erdos66RepresentationWitness)`.
