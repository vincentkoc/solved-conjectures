# Stability of the interval tent for compactly supported Cohn–Elkies witnesses

Let \(f\) satisfy the one-dimensional Cohn–Elkies hypotheses with minimum distance two. Assume also that \(f(x)=0\) whenever \(\lVert x\rVert\ge 2\). Write \(T(x)=\max(0,1-\lVert x\rVert/2)\) and \(\delta=1-\widehat f(0)/(2f(0))\). Then \(0\le\delta<1\), and for every \(x\),
\[
\left|\frac{f(x)}{f(0)}-T(x)\right|
\le \tfrac12\sqrt{(1-\delta)\delta}+2\delta .
\]
Consequently the optimal ratio \(f(0)/\widehat f(0)=1/2\) forces \(f=f(0)T\) in this support class. The host hypothesis outside the ball is \(f(x)\le0\). The support assumption strengthens it to equality. The pinned declaration asks for existence at the optimal ratio. The interval-tent existence certificate is due to the earlier OMA proof. [Pinned Green 42](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/42.lean) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1598) · [OMA interval-tent proof](https://github.com/lefttosolve2/open-math-agents/pull/50)

## Why the coefficient is one half

For a vector of length \(N\), write each entry as its mean plus a zero-sum error. The linear term in the autocorrelation at lag \(j\) weights each entry by its number of neighbours at that lag. Across the interval the two possible weights differ by one. Subtracting their midpoint leaves absolute value \(1/2\). Cauchy–Schwarz bounds the linear term, and the squared norm of the error bounds the quadratic term. Summing this estimate over interval vectors gives the same coefficient for a mixture of autocorrelations.

Fourier positivity of the actual witness makes every finite Toeplitz matrix of its samples positive semidefinite. The support assumption fixes the bandwidth. Successively projecting off the first Gram vector writes its diagonals as sums of autocorrelations supported on windows of that bandwidth, including when a pivot is zero. Letting the matrix length tend to infinity removes its boundary weights. A second limit, in the sampling mesh, identifies the total mass with the integral defining (\widehat f(0)). Classical Boas–Kac–Krein factorization gives another route to compact convolution roots. The formal proof above uses finite Gram matrices. [Ehm, Gneiting and Richards](https://doi.org/10.1090/S0002-9947-04-03502-0)

## Sharpness

Assign the weights \(1-e,1+e,1+e,1-e\) to four consecutive intervals of length \(1/2\). The resulting autocorrelation, up to a constant factor, is a finite sum of translates of the half-width hat. Its Fourier transform is the transform of the hat times the squared modulus of the four-term exponential sum. It satisfies the full spatial and spectral decay hypotheses. Its deficit and its signed normalized error at distance \(1/2\) are
\[
\delta_e=\frac{e^2}{1+e^2},\qquad
\frac{f_e(1/2)}{f_e(0)}-\frac34=\frac{e/2-e^2}{1+e^2}.
\]
The ratio of this error to \(\sqrt{\delta_e}\) tends to \(1/2\) as \(e\downarrow0\). For every \(c<1/2\) and every \(\eta>0\) there is an admissible witness with \(0<\delta<\eta\) whose error at this single distance exceeds \(c\sqrt\delta\). The sharp constant concerns the limit as the deficit tends to zero.

`Green42CompactCertificateStability.bound` and `.equality` prove the upper estimate and rigidity. `Green42CompactSharpWitness.sharp` and `.optimal_coefficient` certify the limiting family and quantified obstruction. The frequency decay of the scaled hat uses the interval-tent Fourier formula and bound in the exact OMA source below. [Original interval-tent contribution](https://github.com/lefttosolve2/open-math-agents/pull/50) · [Shortened proof](https://github.com/lefttosolve2/open-math-agents/pull/63681) · [Audited source](https://github.com/lefttosolve2/open-math-agents/blob/f911f82c1f98be7dde01b15cdd6e7c4e1b556293/proofs/Green42.green_42.variants.dimension_one.lean)

The live OMA proposal also targets the pinned dimension-one existence statement. The DeepMind transport proposal concerns a linked proof of that statement. The estimates here quantify the uniform distance of every radius-two supported witness from the normalized tent. [OMA existence proposal](https://github.com/lefttosolve2/open-math-agents/pull/121995) · [DeepMind transport](https://github.com/google-deepmind/formal-conjectures/pull/7718)

## Replay

With the notebook's pinned Lake environment, run `lake env python3 "$runner" Green42CompactCertificateStability Green42FourBinAutocorrelation`, where `runner` names the notebook's `scripts/replay-research`. The remaining two sources use OMA's root-level declarations. In an isolated module directory put the exact linked OMA file under the physical name `OmaGreen42IntervalTent.lean` (Git blob `ddaa8230f68912d6ed28aaefcffc1f9a77e5619e`). Copy `Green42SplineSpectralBudget.lean.in` and `Green42CompactSharpWitness.lean.in` to their matching `.lean` names. Compile the donor and both supplementary modules in that order, with the notebook objects on the Lean search path.

## Verification

With Lean 4.33.1, 23 notebook modules and the unchanged OMA interval-tent source each received a fresh build and an independent kernel replay. All 140 notebook declarations and 11 declarations from the donor reported only standard axioms, matching the development audit. The host comparison checked the literal existential statement, uniform estimate, equality case, and quantified sharpness against the same upstream definition. The compact-support condition appears explicitly in both directions. Independent receipt SHA-256: `b78b82f78a5403ac9526e3bc5efd040a9a9adde6db6dd0279cb0eab509c929f4`.
