# Interval expansion of unrestricted prime cyclic complements

Let \(A\) be uniform among the \(k=\lfloor\sqrt p\rfloor\)-subsets of \(\mathbb Z/p\mathbb Z\), with \(p\) prime. Put \(I_j(d)=\{0,d,\ldots,(j-1)d\}\) and \(m_c=\lfloor k(\log k-\log\log k+c)\rfloor\). Minimize \(|T+I_k(d)|\) over **all** \(T\) satisfying \(A+T=\mathbb Z/p\mathbb Z\) and all \(d\ne0\). Both choices may depend on \(A\). The minimum is

\[
 k(\log k-\log\log k)+O_{\mathbb P}(k).
\]

The probability of attaining a cardinality at most \(m_c\) tends to zero for \(c<-\log384\). The probability of attaining a cardinality at most \(m_c+k\) tends to one for \(c>\log8\). The upper bound takes a covering progression in its own direction. The lower bound tests every covering complement, including every witness of size at most \(100k\) in the source. The original question of whether such small complements exist with probability tending to one remains open. [Original Green 39 declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean) · [Adaptive progression window](https://github.com/vincentkoc/solved-conjectures/pull/950).

**Stability.** Fix \(c\) and an integer \(R\ge0\) with \(R>2(c+\log384)\). With probability tending to one, *every* pair \((T,d)\) covering at expansion at most \(m_c\) has fewer than \(R\) cyclic runs in \(T+I_k(d)\). An end is an occupied site whose successor in direction \(d\) is unoccupied. For a proper nonempty subset these mark the runs. Erosion gives a canonical superset of \(T\) that still covers, has the exact same thickening, and has at most as many ends. The estimate constrains the thickening even when \(T\) has holes inside those runs.

## Finite bounds

Independently include each site of the prime cyclic group with probability \(0<s<1\), and write \(q=1-s\). For arbitrary nonempty sets \(B,E\) of sizes \(b\le t\le p/2\), the probability that \(A+E\) covers the group is at most

\[
  \exp\!\left(-\frac{p b s q^t}{3|E-B|}\right).
\]

Write \(h(z)=|E\cap(z+E)|\). Pollard's truncated-convolution inequality bounds the sums of the binomial coefficients of the overlap sizes by the triangular overlap profile. Weight its positive coefficients by \((s/q)^j\) to obtain \(\sum_z(q^{t-h(z)}-q^t)\le(1-q^t)(1+2q/s)\). For the number \(H\) of vacant sites in \(B\), the mean is \(bq^t\). The overlap estimate gives \(s\,\mathbb E H^2\le3\mathbb E H\), hence \(\mathbb P(H>0)\ge bsq^t/3\). Every indicator that a translated test block is covered reads the variables in a translate of \(B-E\). Each variable appears in \(|E-B|\) blocks. The regular case of Finner's inequality bounds the probability of their intersection. The singleton-test estimate and the source of the binary product inequality are documented in the [earlier fixed-confidence result](https://github.com/vincentkoc/solved-conjectures/pull/924). [Pollard](https://doi.org/10.1112/jlms/s2-8.3.460) · [Finner](https://doi.org/10.1214/aop/1176989534) · [Bollobás, Janson and Riordan](https://arxiv.org/abs/0910.3815).

For \(U=T+I_j(d)\) with \(r\) ends, remove the \(j-1\) sites ending at each end. Those tails are disjoint. The remaining set \(E\) contains \(T\), has \(t=|U|-r(j-1)\) sites and has at most \(r\) ends. Taking \(B=I_t(-d)\) gives \(|E-B|\le t(1+r)\). In a fixed nonzero direction, membership at zero and the \(2r\) boundary changes encode \(U\), so there are at most \(2\binom p{2r}\) candidates. The factor \(q^{-r(j-1)}\) from erosion offsets this count. The quantitative bound on the biased sample is \(2p(p+1)/p^4\) when \(2m\le p\), \(s(j-1)\ge1/2\), and \(p s q^m\ge192\log p\). A single monotone comparison transfers the whole event to the fixed-size sample.

For stability, shorten the test from \(k\) to \(n=\lfloor k/2\rfloor+2\). When \(n\le k\), \(|T+I_n(d)|+r(k-n)\le|T+I_k(d)|\) by applying erosion to the shorter thickening. The same probability bound applies to the shorter test. Comparing the two floored windows gives the stated restriction on \(R\). [Exact-size catalogue comparison](https://github.com/vincentkoc/solved-conjectures/pull/952).

## Verification

Lean 4.33.1 independently replayed the 5 modules affected in this qualification and audited 11 named axiom reports. The dependency-closed comparison qualified another 100 modules and 194 reports. A fresh comparison against the original declaration included 10 named reports and checked 282 upstream sources and 1,405 object components. Every reported axiom was among `propext`, `Classical.choice` and `Quot.sound`.

Exact enumeration checked 1,242 global overlap profiles, 1,185 arbitrary-block moment bounds, and 1,185 translated-block product bounds. A separate finite check verified 65,052 canonical erosions and 442,376 nested dilation inequalities. The live duplicate search covered DeepMind, Open Math Agents, the personal notebook and Left to Solve. The full list of 27,722 solved records contained the one-percent variant. The related OMA reduction and its first hypothesis address the original minimum-cover problem. Neither states the interval-expansion or cyclic-run bound. [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/116387) · [first hypothesis](https://github.com/lefttosolve2/open-math-agents/pull/133862). [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1595) · [OMA variant](https://github.com/lefttosolve2/open-math-agents/pull/13768).
