# The first transition in the terminal covering cost

Let \(G=\mathbb Z/(qd)\), and reduce \(A\subseteq G\) to \(C\subseteq\mathbb Z/q\). Write \(\tau(C)\) for the least number of translates of \(C\) covering its group. The terminal cost \(t_k(A)\) is the eventual minimum of \(|T+S_1+\cdots+S_r|\) over \(A+T=G\) and \(|S_i|\ge k\), with all choices made after seeing \(A\). [Terminal quotient formula](TERMINAL-QUOTIENT-COVER-COST.md).

Suppose \(0<k\le d\), \(A\ne\varnothing\), and \(d\) is the only divisor of \(qd\) in \([k,Rd]\). Then
\[
 t_k(A)\le Rd\quad\Longleftrightarrow\quad\tau(C)\le R .
\]
Throughout this range \(t_k(A)=d\,\tau(C)\). A periodic cover of size at most \(Rd\) has a subgroup of periods of order in \([k,Rd]\). The cyclic group has exactly one subgroup of order \(d\). Its quotient cover costs \(d\) times as much when lifted. [Exact cutoff](Green39IsolatedQuotientOrders.lean) · [cyclic kernel](Green39CyclicCoverFibres.lean).

## A nondegenerate limit

Let \(q\to\infty\), \(q\le d\), \(0<k\le d\), and let \(A\) be a uniformly random \(k\)-subset of \(\mathbb Z/(qd)\). If \(d\) is the only divisor of \(qd\) in \([k,2d]\) and \(k/q-\log q\longrightarrow c\), then
\[
 \Pr(t_k(A)=d)\to e^{-e^{-c}},\qquad
 \Pr(t_k(A)=2d)\to1-e^{-e^{-c}},\qquad
 \Pr(t_k(A)>2d)\to0.
\]
The same atom probabilities already hold *exactly* at each finite order \(r\) with \(r\lceil k/2\rceil\ge2d\). In particular, \(r=4\lceil d/k\rceil\) suffices. For any nonempty sample the Kneser growth bound forces all values below \(2d+1\) to agree with the terminal value by that order. [Finite-order readout](Green39FiniteQuotientReadout.lean).

The exact chance of the first atom is the probability that every residue class modulo \(q\) is occupied. The event above the second atom has probability at most \(q\exp(-2k/q)\). Two fixed quotient cosets suffice for this bound. The divisor hypothesis rules out intervening costs associated with competing subgroups. [Two-point law](Green39TerminalTwoPointLaw.lean) · [finite tail estimate](Green39QuotientAtomTails.lean).

The first probability is the classical coupon-collector profile. The proof uses the notebook's disjoint-fibre Bernoulli identity and a two-sided comparison with sampling without replacement. At Bernoulli inclusion probability \(\rho\), the model probability is exactly \((1-(1-\rho)^d)^q\). Shifting the sample mean by \(q/\log q\) in both directions lets us bound the fixed-size probability with vanishing error. The contribution here is the transfer from quotient occupancy to the optimum over *all* terminal covers. [Erdős and Rényi](https://real.mtak.hu/201134/) · [earlier quotient calculation](Green39QuotientHitLaw.lean) · [exact-size limit](Green39CouponSliceLaw.lean).

## Realization on the square-root slice

For every real \(c\), take primes \(\ell\to\infty\) and choose \(q\) to be the least prime greater than \(\exp(\sqrt\ell-c)\). Put \(d=q\ell\) and \(N=q^2\ell\). The ordinary prime number theorem gives \(\log q=\sqrt\ell-c+o(1)\). With the actual sample size \(k=\lfloor\sqrt N\rfloor\), we have \(k/q=\sqrt\ell+O(1/q)\). Eventually \(q<k\le q\ell\) and \(2q\ell<q^2\). The only divisor of \(N\) in \([k,2q\ell]\) is \(q\ell\). This realizes every parameter in the two-point law on cyclic critical-size samples. [Prime construction](Green39PrimeSquareCouponFamilies.lean) · [sample-size identity](Green39TerminalCouponRealization.lean) · [pinned PNT+ specialization](Green39UnconditionalCouponLaw.lean.in).

Cyclic semiprimes \(N=qd\) with primes \(q<k\le d\) also satisfy the finite isolated-order criterion when \(2<q\). The exact prime Green 39 statement concerns the probability of a cover with at most \(100\lfloor\sqrt p\rfloor\) centres at order zero. Its limiting probability and higher transitions for the terminal statistic remain open. [Finite group-order criteria](Green39CouponOrderFamilies.lean) · [canonical source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean).

## Verification

Lean 4.33.1 independently replayed 17 new notebook modules with 50 named axiom reports. A further 120 modules and 237 reports qualified from previous dependency-closed receipts. The fresh comparison with the canonical Green 39 declaration included 11 named reports. The input audit matched 282 pinned upstream sources and 1,405 object components. All reported axioms were among `propext`, `Classical.choice` and `Quot.sound`.

For the release source, the final independent run replayed 10 affected modules and audited 29 declarations. It reused 127 dependency-closed kernels and 258 named reports. The development and independent objects gave the same 51 named reports in the full comparison with the pinned declaration.

The supplemental proof uses `WeakPNT` from PNT+ revision `55270df807213fc3584523d09e0311d7dc073ff5`. A separate replay compiled and kernel-checked 15 original PNT+/Architect modules and `Green39UnconditionalCouponLaw` against the verified notebook objects. Its four named axiom reports cover `WeakPNT`, `mangoldt`, `mixture` and `prescribed`. Each used only the three axioms listed above. The release replay requalified the 15 original external objects, then compiled and kernel-checked the specialization against the final notebook objects and reran all four named reports. The pinned Wiener source also contains unfinished `prelim_decay_2` and `prelim_decay_3`. The named reports for `WeakPNT` and the three specialization declarations exclude `sorryAx`. [Pinned Wiener proof](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean).

The optional specialization uses the pinned PNT+ project with `PrimeNumberTheoremAnd.Wiener` built. In a disposable notebook snapshot, copy `research/green/Green39UnconditionalCouponLaw.lean.in` to its sibling `Green39UnconditionalCouponLaw.lean`, prepend that PNT+ checkout’s Lake object and source paths to the pinned Formal Conjectures environment, and run `lake env python3 "$runner" Green39UnconditionalCouponLaw`. The ordinary module `Green39TerminalCouponRealization` replays with the standard notebook runner. [PNT+ proof](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [prior pinned joint replay](../arxiv/theta-sum/NATURAL-PRIME-MEAN.md).

Finite enumeration compared both sides of the cutoff equivalence and the exact cost on 11,638 sample–cutoff pairs across nine isolated-order parameter sets. A second enumeration checked 102,356 finite-order atom comparisons across 13 abelian groups. Exact occupancy-polynomial calculations at orders \(50,98,363,507\) checked both atom masses and the finite two-coset tail bound. The release search covered DeepMind, Open Math Agents, the personal notebook and 28,099 Left to Solve records. The pinned declaration’s later edit concerns `variant_theta`. [DeepMind change](https://github.com/google-deepmind/formal-conjectures/pull/4183). The existing solve record is for the one-percent variant. The earlier fixed-centre notebook window supplies the disjoint-fibre coupon calculation. Two broad Open Math Agents matches concern the Chowla two-point function and algebraic-integer configurations. [Fixed-centre window](https://github.com/vincentkoc/solved-conjectures/pull/934) · [Chowla reduction](https://github.com/lefttosolve2/open-math-agents/pull/111516) · [Erdős 89 reduction](https://github.com/lefttosolve2/open-math-agents/pull/19910). [DeepMind discussion](https://github.com/google-deepmind/formal-conjectures/issues/1595) · [one-percent variant](https://github.com/lefttosolve2/open-math-agents/pull/13768).
