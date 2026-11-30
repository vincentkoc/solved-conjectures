# Prime classes that must change in a tenfold cover

Fix an auxiliary threshold \(P\). There are constants \(b_P>0\) and \(N_P\) such that, for every \(N\ge N_P\), **every** tenfold prime-residue cover of \([1,N]\) has a prime
\[
  P<p\le 1+N\exp\!\bigl(-b_P(\log\log N)^8\bigr),
  \qquad a_p\not\equiv0\pmod p .
\]
The conclusion is a necessary condition on a successful cover. The existence question in Green 45 remains open. The proof checks the prime range, interval, multiplicity and eventual quantifier of the pinned declaration. [Green’s problem 45](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.45) · [Pinned Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/45.lean) · [Statement correction](https://github.com/google-deepmind/formal-conjectures/pull/5760)

More generally, fix \(r\ge1\) and \(P\). For every sufficiently large \(N\), take any \((r+2)\)-fold cover. The classes at primes up to \(P\) and above \(Y\) can be arbitrary and can change with \(N\). If every prime \(P<p\le Y\) has the zero class, then
\[
  \log(N/Y)\ge b_{P,r}(\log\log N)^r
  \qquad(1\le Y\le N).
\]
In particular, leaving all intermediate classes at zero up to \(N/z\) for a fixed \(z>1\) fails even for threefold coverage. The exponent for twofold coverage would be zero. The pinned Erdős 689 file records a proof of that distinct twofold statement. Its finite auxiliary switches and large-prime repairs motivate the construction class considered here. [Twofold discussion](https://www.erdosproblems.com/forum/thread/689) · [Chojecki’s twofold construction](https://www.ulam.ai/research/erdos689.pdf) · [Pinned Erdős 689 proof reference](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/689.lean)

## Counting argument

Let \(D\) be the product of the auxiliary primes assigned a nonzero class and put \(X=\lfloor N/D\rfloor\). At a witness \(Dm\), none of the prime divisors of \(D\) gives a hit. Outside \(D\), a zero-class hit requires a prime factor of \(m\). A switched prime \(p\nmid D\) hits at most \(1+\lfloor X/p\rfloor\) witnesses. Thus, for every subset \(S\subseteq[1,X]\) and every \(h\)-fold cover,
\[
  \sum_{m\in S}(h-\omega(m))_+
  \ \le\!
  \sum_{\substack{p\le N,\ p\nmid D\\ a_p\not\equiv0\pmod p}}
  \bigl(1+\lfloor X/p\rfloor\bigr).
\]
This finite inequality holds for any \(D>0\) whose prime factors were switched. Only finitely many such products arise from primes at most a fixed \(P\). Taking the minimum of their constants makes the final bound uniform in the choice of switches. [Finite cost proof](Green45MovedResidueDebt.lean) · [Auxiliary-menu theorem](Green45MovedAuxiliaryMenu.lean)

Write \(W_j(X)=\{1\le m\le X:\omega(m)\le j\}\). Adjoining a prime \(p\le B\) to a witness in \(W_j(\lfloor X/p\rfloor)\) has at most \(j+1\) predecessors for each target. Iterating the resulting inequality and applying Chebyshev’s lower estimate yields \(\#W_{r+1}(X)\gg_r X(\log\log X)^r/\log X\). The order of growth here is classical. The proof needs only a lower bound and reuses the notebook’s Euler-product estimate for reciprocal prime mass. [Recurrence](Green45AlmostPrimeRecurrence.lean) · [All-length lower bound](Green45AlmostPrimeGrowth.lean) · [Reciprocal-prime estimate](../arxiv/2211.10788/HosoyaPrimeHarmonicBounds.lean) · [A simple proof of a theorem of Landau](https://doi.org/10.1017/S0013091500021349)

For \(Y\ge\sqrt N\), reverse the divisor sum over \(p>Y\). Its positive quotient indices satisfy \(j\le N/Y\), and each contributes at most \(\pi(\lfloor N/j\rfloor)\). Chebyshev’s upper estimate and the harmonic sum give total terminal capacity \(\ll N(2+\log(N/Y))/\log N\). For \(Y<\sqrt N\), the desired logarithmic gap follows directly. Comparing the two bounds proves the cutoff. Choosing the smallest switched prime above \(P\) gives the displayed tenfold statement. [Terminal prime interval](Green45MovedTailCapacity.lean) · [Cutoff theorem](Green45MovedCutoff.lean) · [Unrestricted witness implication](Green45NecessaryPrimeSwitch.lean)

## Verification

Lean 4.33.1 rebuilt and independently kernel-replayed ten new modules and the published harmonic-prime lemma’s module. All 29 new named declarations and the published lemma agreed with the development axiom reports. They used only axioms among `propext`, `Classical.choice` and `Quot.sound`. A generated comparison checked the full type of `Green45.green_45`, the unrestricted prime-switch theorem, the implication for the original witnesses and the general auxiliary-menu cutoff. The pinned host inventory covered 283 sources and 1,415 object components. Finite checks tested 933,845 pointwise dilation cases across 35,565 residue assignments and 1,800 recurrence instances.
