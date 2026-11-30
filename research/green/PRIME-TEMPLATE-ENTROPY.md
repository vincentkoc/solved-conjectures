# How many fixed templates cover at the prime window?

Fix \(0<\rho<1\), let \(p\) be prime, and write \(k=\lfloor\sqrt p\rfloor\). Choose \(A\) uniformly among the \(k\)-subsets of \(\mathbb Z/p\mathbb Z\). Call a template \(T\) useful if \(\Pr(A+T=\mathbb Z/p\mathbb Z)\ge\rho\). Count every labelled \(m\)-set, including translates and dilates. For \(c>-\log(1-\rho)\) and \(m=\lfloor k(\log k+c)\rfloor\), let \(N_p\) count the useful templates. Along the primes,
\[
  \log N_p=\Theta_{\rho,c}(k\log k),\qquad
  \frac{\log(N_p/\binom p m)}{k(\log k)^2}\longrightarrow -1.
\]
Thus exponentially many templates achieve the required confidence, yet they occupy a vanishing fraction of the size slice with an explicit leading logarithmic rate. The offset condition places the budget strictly above the interval construction's sufficient threshold. The two-sided count below that threshold and the limiting constant in \(\log N_p/(k\log k)\) remain open here. [Endpoints](Green39SuccessfulTemplateEntropy.lean) · [Prime window](PRIME-FIXED-TRANSLATE-WINDOW.md)

## A geometric condition on every useful template

Write \(\delta_T(d)=|T\setminus(d+T)|\) and \(H_L=\{d:\delta_T(d)<L\}\). For every real \(c\) and positive \(\rho\) there is an integer \(D>0\), independent of \(p,T\), such that every sufficiently large prime and every useful \(T\) with \(|T|\le k(\log k+c)\) satisfy
\[
 |H_{Dk}|\ \ge\ \tfrac14\rho e^{-c}k,\qquad
 |H_{Dk}+H_{Dk}|\ \le\ 8Dk .
\]
In particular the doubling ratio of this specific set is at most \(32D e^c/\rho\). Exact periods of a proper nonempty set in prime order consist of zero alone. Here translations may change a bounded multiple of \(k\) entries, even when \(|T|\) is of order \(k\log k\). [Structure theorem](Green39NearPeriodAddition.lean) · [Abundance of periods](Green39EffectiveTemplatePeriods.lean)

For the finite inverse estimate put \(n=p-|T|\), let \(\mu\) be the expected number of uncovered residues, and \(P\) the cover probability. Conditional avoidance of a second translate has hypergeometric factor \(f(n,k,\delta)=\binom{n-\delta}k/\binom nk\). Split the sample in two parts and subtract the factor at \(\delta=|T|\). For \(\delta\ge L\), the unused half supplies exponential damping. Pollard's popular-sums theorem controls the sum of the remaining differences. Near the prime window this yields \(P\mu\le(1-P)(|H_{Dk}|+18k e^{-D/6})\); the prime-window lower bound on \(\mu\) supplies the first estimate. Subadditivity of \(\delta_T\) implies \(H_L+H_L\subseteq H_{2L}\). Another instance of Pollard gives \((L+1)|H_L|\le(2L)^2\) when \(2L\le |T|\le p/2\), which supplies the second estimate. Second-moment criteria using pair correlations also occur in Falgas-Ravry, Larsson and Markström's treatment of independent structured coupons, Theorem 3.3. [Pollard](https://doi.org/10.1112/jlms/s2-8.3.460) · [Structured coupons](https://arxiv.org/pdf/1601.04455#page=10) · [Split sample](Green39SplitAvoidance.lean) · [Finite inverse inequality](Green39PeriodVacancyBound.lean) · [Tail estimate](Green39HalfSampleRemainder.lean)

## Counting both sides

A nonzero \(d\in H_{Dk}\) runs through the entire prime cycle. Membership at zero and the sites where membership changes along \(d\) determine \(T\). At most \(2Dk\) sites change. Counting the direction and the boundary gives \(\log N_p=O_{\rho,c}(k\log k)\). For the lower bound choose \(a\) strictly between \(-\log(1-\rho)\) and \(c\). A cyclic interval of size \(h=\lfloor k(\log k+a)\rfloor\) achieves the confidence for large primes. Each of its \(\binom{p-h}{m-h}\) extensions still qualifies. Consequently every \(x<c-a\) satisfies \(\log N_p>xk\log k\) eventually. Finally \(\log\binom p m\sim k(\log k)^2\). [Boundary code](Green39CyclicBoundaryCode.lean) · [Upper count](Green39SuccessfulTemplateCount.lean) · [Extensions](Green39SuccessfulExtensions.lean) · [Two-sided rates](Green39TemplateCatalogueEntropy.lean) · [Full-slice entropy](Green39AllTemplateEntropy.lean)

## Relation to Green 39 and verification

Green's source chooses the centres after observing the random \(A\) and asks whether \(100k\) suffice with probability tending to one. This count fixes each \(T\) before sampling \(A\), studies logarithmic budgets, and quantifies the size of the successful catalogue. Burntgogi treats the separate \(1.01k\) variant. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean) · [DeepMind discussion](https://github.com/google-deepmind/formal-conjectures/issues/1595) · [One-percent variant](https://github.com/lefttosolve2/open-math-agents/pull/13768)

Lean 4.33.1 independently replayed all 16 new modules and audited 27 named theorem reports. The dependency audit qualified 90 earlier modules and 159 reports. A fresh comparison against the pinned source checked the adaptive quantifier, exact-size sampling, prime filter, fixed-template catalogue and limiting normalization, with six named axiom reports. All reported axioms lay in `propext`, `Classical.choice` and `Quot.sound`. The upstream dependency check covered 282 sources and 1,405 object components.

Exact finite enumeration checked 7,926,193 triangle inequalities and 92,408 period profiles at primes through 17, plus 119,700 boundary encodings through 13. A separate test at primes through 11 checked 12,245 split-sampling bounds. Direct counting at five primes checked 35,404 extension bounds and 172,950 successful supersets. Codex assisted with formalization and verification. [Replay instructions](../README.md#replay)
