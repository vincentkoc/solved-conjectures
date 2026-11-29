# Variance at each primitive conductor

Write \(R(p)=S(p)/p-\frac12\log p\) for the [pinned theta sum](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean). For each primitive character \(\chi\), let \(C_\chi\) be its coefficient in the [prime variance of \(R\)](ThetaSpectralVariance.lean). Let \(A(q)\) be the sum of \(|C_\chi|^2\) over characters of conductor exactly \(q\).

There are absolute \(c,C>0\) such that \(c/q^2\le A(q)\le C/q^2\) for **every odd \(q>1\)**. At every other conductor the mass is zero. For all sufficiently large odd \(q\), the lower constant may be taken to be \(1/32768\). The previous per-conductor upper bound was proportional to \(1/(q\varphi(q))\), whose ratio to \(q^{-2}\) is unbounded. The previous lower bound at large odd conductors is in [the period-deficit proof](PERIOD-DIVISOR-DEFICIT.md).

For any nonnegative conductor weights \(a(q)\), the character sum \(\sum_\chi a(\operatorname{cond}\chi)|C_\chi|^2\) converges exactly when \(\sum_{q>1,\ q\text{ odd}}a(q)/q^2\) converges. When finite, the two sums bound one another with the same absolute constants. Indicators of arbitrary sets of conductors give estimates for their entire variance contribution. For \(a(q)=q^s\) the sharp range is \(s<1\), including divergence at \(s=1\). These are statements about squared magnitudes in the limiting prime variance. Pointwise positivity and the sign of an individual prime sum remain open.

## Kernel replay

Independent Lean 4.33.1 replay checked 98 modules, including the 97 notebook sources and the pinned DeepMind source. All 457 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## The primitive fourth moment

For the primitive odd characters \(G_q\) at an odd modulus \(q\), the proof gives
\(\sum_{\chi\in G_q}|L(1,\chi)|^4\ll\varphi(q)^2/q\) uniformly in all sufficiently large \(q\). It uses a short Dirichlet polynomial \(P_N\), \(N=\lfloor q^{1/8}\rfloor\). For \(a\ne b\) the primitive odd trace at \(a,b\) is bounded by \(\tau(q)(a+b)\) through Möbius inversion. In the expansion of \(\sum|P_N|^4\), the integer product diagonal costs at most \(|G_q|\sum_n d(n)^2/n^2\). The remaining terms cost at most \(2\tau(q)N^2 H_N^4\). Full-character orthogonality and the tail beyond \(q^2\) control the mean square of \(L(1,\chi)-P_N(\chi)\). These errors fit within \(\varphi(q)^2/q\); the primitive population does too.

The coefficient formula converts this fourth moment to the upper bound for \(A(q)\). At small odd conductors the primitive odd population is positive by its exact count and local prime-power factors. Nonvanishing of \(L(1,\chi)\) makes each such conductor contribute. Grouping the primitive modes by exact conductor gives the weighted criterion. The [canonical variance identity](ThetaSpectralVariance.lean) uses the fixed-progression prime number theorem, independently discharged in [the period-deficit note](PERIOD-DIVISOR-DEFICIT.md). The conductor comparisons themselves carry no analytic hypothesis.

## Scope and sources

[Berndt and collaborators](https://arxiv.org/abs/2501.03234) state the prime-sum conjectures. [DeepMind issue 7589](https://github.com/google-deepmind/formal-conjectures/issues/7589) gives Hardy-row reductions. [Xu and Zhang, Lemma 7](https://www.impan.pl/shop/en/publication/transaction/download/product/82312) obtain asymptotics for twisted products of two squared \(L(1,\chi)\) values over all odd characters, allowing principal-character restrictions. The object estimated here is the primitive-conductor part of this particular theta variance. The proof of its fourth-moment bound is included. No priority claim is made.

The main declarations are [ThetaAllConductorEnergy.original](ThetaAllConductorEnergy.lean), [ThetaWeightedConductorCriterion.original and sums](ThetaWeightedConductorCriterion.lean), and [ThetaConductorPowerThreshold.original](ThetaConductorPowerThreshold.lean). The latter imports the whole proof. Replay from the pinned Formal Conjectures Lake environment with the notebook's `scripts/replay-research` runner and target `ThetaConductorPowerThreshold`.
