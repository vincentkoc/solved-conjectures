# The first repeated factorial residue at its pair-count scale

Write \(N=p-1\). For each occupied residue \(y\), let \(m_y\) count its indices in \(1,\ldots,p-1\). The ordered equal-pair count \(V_p=\sum_y m_y(m_y-1)\) excludes the diagonal. Draw the \(N\) indices in uniformly random order. For \(V_p>0\), let \(S_p(t)\) be the probability of seeing pairwise distinct factorial residues through the first \(\lfloor tN/\sqrt{V_p}\rfloor\) draws. Survival after more than \(N\) draws is zero. At an admissible sample size \(h\) the denominator is \(\binom Nh\). [Index probabilities](Erdos478FactorialBirthdaySamples.lean) · [Pair count](Erdos478ArithmeticPairMass.lean) · [Sample size](Erdos478IntrinsicSampleSizes.lean)

For every \(\varepsilon,\eta>0\) and every finite modulus bound \(M\), all sufficiently large \(X\) have the following property. In each reduced class \(a\bmod m\) with \(1\le m\le M\), more than \(1-\eta\) of the primes \(p\le X\) in that class satisfy, **simultaneously for every real \(t\ge0\)**,
\[
 e^{-t^2/2}-\varepsilon < S_p(t) < (1+t)e^{-t}+\varepsilon .
\]
In particular a relative-density-one set of primes has collision-free probability greater than one half at \(\lfloor N/\sqrt{V_p}\rfloor\) draws and less than one half at \(\lfloor2N/\sqrt{V_p}\rfloor\). The prime denominator counts primes up to \(X\) in the specified class. The probability inside the prime event uses subsets of indices at that one prime. [Prime-class curves and median](Erdos478NaturalIntrinsicBirthdayLaws.lean.in)

There is also a joint quantitative statement. Fix \(0<A<1/200\) and \(\varepsilon>0\). First take \(K\) sufficiently large, then any finite \(M\), then \(X\) sufficiently large for \(K,M\). More than \(1-\exp(-AK/\log K)\) of the primes in each indicated class satisfy the whole-curve bounds and \(V_p\ge2\lceil0.9K/\log K\rceil\). For **every** prime the classical factorial pair estimate gives \(V_p\le10N\lfloor\sqrt N\rfloor\). In particular the spacing \(\sqrt{V_p}/N\) of attainable scaled sample sizes tends to zero along every sequence of primes tending to infinity. The lower bound on \(V_p\) uses the notebook's reduced-class image deficits. [Arithmetic bounds](Erdos478ArithmeticPairMass.lean) · [Spacing](Erdos478FactorialMassMesh.lean) · [Class deficits](Erdos478NaturalReducedClassDeficits.lean.in)

## Sampling argument

Keep each index independently with probability \(x\). The chance that no fiber contributes two indices is
\[
 B(x)=\prod_y(1-x)^{m_y-1}\bigl(1+(m_y-1)x\bigr).
\]
Differentiating the logarithm of each factor gives, for \(0\le x<1\) and \(V=V_p>0\),
\[
 \exp\bigl(V(\log(1-x)+x)\bigr)
 \ \le B(x)\le (1+x\sqrt V)\exp(-x\sqrt V).
\]
If \(b\ge\max_y(m_y-1)\) and \(b>0\), a second upper estimate is \(\exp[-Vx^2/(2(1+bx))]\). These inequalities apply to any finite population and map. The subset generating polynomial identifies \(B\) with the binomial mixture of fixed-size survival probabilities. Monotonicity in the sample size and the exact binomial variance bound the transfer error by \(2/(e^2 h)\) when the mean draw count is moved from \(h\) to \((1\pm e)h\), with \(0<e\le1\) and \((1+e)h<N\). Taking \(e=h^{-1/4}\) gives a vanishing error. Monotonicity of survival controls the small and large \(t\) tails, and compactness controls all intermediate \(t\) at once. [Fiber inequalities](Erdos478BernoulliPairEnergy.lean) · [Mixture identity](Erdos478InjectiveSampleMixtures.lean) · [Fixed-size transfer](Erdos478RelativeThinningSandwich.lean) · [Uniform bounds](Erdos478UniformBirthdayEnvelopes.lean)

Along a sequence of primes with \(p,V_p\to\infty\) and \(\max(1,\max_y(m_y-1))/\sqrt{V_p}\to0\), the fixed-size survival probability tends to \(\exp(-t^2/2)\) for each fixed \(t>0\). The bound on the largest fiber is an explicit hypothesis. The unconditional arithmetic result gives two enclosing curves. The canonical Erdős 478 asks for the limiting fraction of distinct factorial residues, which remains open. [Conditional limit](Erdos478FactorialIntrinsicTails.lean) · [Pinned host](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## Sources and verification

Schulte-Geers’s Theorem 6.1 gives limiting laws for collision times of general finite maps, including sampling without replacement. Its pair parameter \(2s_2\) is \(V_p\) here. Diffuse fibers give the Rayleigh survival law, and a single dominant fiber gives the other bounding curve. The proof here derives finite inequalities and applies the two bounds simultaneously in reduced prime classes of the factorial map. Garaev, Luca and Shparlinski give the classical factorial equal-pair estimate in Theorem 1 with \(\ell=1,\lambda=0\). Historical priority for the joint prime-class statement is unestablished. [Schulte-Geers](https://arxiv.org/abs/1402.5547) · [Garaev, Luca and Shparlinski](https://arxiv.org/abs/math/0403424) · [Verified factorial energy](ModularFactorialDecoding.md)

From the pinned Formal Conjectures Lake environment use the supplemental target `intrinsic-birthday-envelopes` in the [replay script](replay-natural-density). Lean 4.33.1 independently kernel-replayed all 487 modules on the pinned dependency graph (793 direct imports, including 275 analytic modules). All 22 new objects reproduced their development hashes. The audit matches all 93 new declarations and 17 prerequisites, with 16 typed scope comparisons. Only the separately compared upstream conjecture has its original placeholder axiom.
