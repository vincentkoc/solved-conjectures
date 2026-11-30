# Exact optima for long interval expansions

Choose a uniform \(k=\lfloor\sqrt p\rfloor\)-subset \(A\) of the prime cyclic group. Write \(I_j(d)=\{0,d,\ldots,(j-1)d\}\) and let \(M(A)\) be the least \(j\) for which some nonzero \(d\) satisfies \(A+I_j(d)=\mathbb Z/p\mathbb Z\). In the second optimization the complement \(T\) is unrestricted:

\[
 H_L(A)=\min_{d\ne0,\ A+T=\mathbb Z/p\mathbb Z}|T+I_L(d)|.
\]

Fix any real \(\lambda>1+\log3072\). With probability tending to one, **simultaneously for every integer \(L\ge\lambda k\)**,

\[
 H_L(A)=\min\{p,\ M(A)+L-1\}.
\]

One may take \(\lambda=10\). Every minimizing pair with a proper thickening has exactly one cyclic run in that direction. Its erosion is a translate of a length-\(M(A)\) progression and is itself a covering complement. The identity includes the saturated range where the answer is \(p\). The threshold stated here suffices for this conclusion. The pinned Green 39 question asks whether unrestricted complements of cardinality at most \(100k\) exist with high probability. [Pinned Green 39](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean).

## Deterministic certificate

For any nonempty sample and integers \(1\le s\le L\), the same equality and optimizer classification hold whenever
\[
 M(A)+2s\le H_s(A)+L.
\]
If a thickening has at least two ends, shortening it from \(L\) to \(s\) removes at least \(2(L-s)\) sites. The certificate makes its cardinality at least \(M(A)+L\). A shortest covering progression attains cardinality at most \(M(A)+L-1\). For a proper competitive thickening with one end, its erosion still covers and has at most one end. Iterating a nonzero step forward from any occupied site reaches an end before visiting more than the cardinality of the set. When all those ends coincide, the set is a translated interval. This elementary cyclic argument identifies the optimizer, including the case where \(T\) has holes. Vosper's critical-pairs theorem treats the wider equality problem for sumsets of prime order. [Vosper](https://doi.org/10.1112/jlms/s1-31.2.200).

Take \(s=\lfloor k/2\rfloor+2\). For each fixed \(b<-\log384\), the [half-length test](https://github.com/vincentkoc/solved-conjectures/pull/957) gives \(H_s(A)>\lfloor k(\log k-\log\log k+b)\rfloor\) with high probability. The [progression upper window](https://github.com/vincentkoc/solved-conjectures/pull/950) gives \(M(A)\le\lfloor k(\log k-\log\log k+c)\rfloor\) for \(c>\log8\) with high probability. Choose \(b,c\) with \(1+c-b<\lambda\); both events together imply the certificate for every eligible length. No independence between these events is required.

## Finite example and verification

Modulo 23 let \(A=\{2,6,11,14\}\), so \(|A|=\lfloor\sqrt{23}\rfloor\). Its shortest covering progression has length 10. But \(T=\{0,1,2,3,7,8,9,10\}\) covers with \(A\), and \(|T+I_2(1)|=10<11\). This rules out extending the exact formula unconditionally to short intervals.

Lean 4.33.1 independently replayed the 3 modules affected in this qualification and audited 5 named axiom reports. The dependency-closed comparison qualified another 110 modules and 215 reports. A fresh comparison against the original declaration included 9 named reports and checked 282 upstream sources and 1,405 object components. Every reported axiom was among `propext`, `Classical.choice` and `Quot.sound`.

A separate finite enumeration checked 9,234 parameter choices satisfying the deterministic certificate across 286 small-prime samples. In 4,120 nonsaturated cases it also checked every minimizer's run count. The duplicate search covered live DeepMind and Open Math Agents issues and PRs, Left to Solve and the personal notebook. The 27,759 solved records contained the one-percent variant. The related OMA reduction and first hypothesis address the minimum covering cost. [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/116387) · [first hypothesis](https://github.com/lefttosolve2/open-math-agents/pull/133862). [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1595) · [OMA variant](https://github.com/lefttosolve2/open-math-agents/pull/13768).
