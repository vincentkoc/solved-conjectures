# Prime-power restrictions on the successor of a Jones degree

Let \(P_j=342+x+\cdots+x^j\) and \(N=j+1\). Assume \(j>0\), \(\gcd(N,341)=1\), and \(P_j\) is reducible over \(\mathbb Q\). For an odd prime \(q\), put
\[
 a=v_q(N),\qquad H_q=\max\{v_q(11^{q-1}-1),v_q(31^{q-1}-1)\},\qquad L_q=\lfloor\log_q402\rfloor .
\]
**If \(a>H_q+L_q\), some prime \(\ell>q\) dividing the same \(N\) satisfies \(\ell\equiv1\bmod q^{a-H_q-L_q}\).** The cofactor of \(q^a\) can have arbitrary size and prime support. The earlier two families for \(30\cdot3^b-1\) and \(30\cdot5^b-1\) came from a common multiplier on smooth moduli. [Main statements](CunninghamJonesLargestPrimePowers.lean) · [Earlier common multiplier and smooth families](FourthSmoothPeriods.md)

In particular, if \(q>402\) and \(q^2\mid N\), at least one of the following holds: \(11^{q-1}\equiv1\bmod q^2\), \(31^{q-1}\equiv1\bmod q^2\), or \(\ell\equiv1\bmod q^{a-1}\) for a larger prime \(\ell\mid N\). When \(q\) is the largest prime factor of \(N\), the last option is impossible. In that case \(q^a\le31^{q-1}-1\) without either ordinary-prime assumption. At \(q=409\), the remainders of the two Fermat powers modulo \(409^2\) are 32,312 and 147,241. Thus **every \(P_{30\cdot409^b-1}\) with \(b\ge2\) is irreducible**. The first degree is 5,018,429. This concerns Jones's fourth polynomial parameter. The other surviving degrees and both exact integer-chain infinitude conjectures remain open. [Degree family](CunninghamJonesLargestPrimePowers.lean) · [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned integer-chain predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

## Localizing the common multiplier

Write \(N=Mq^a\) with \(q\nmid M\). Take any \(D>0\) for which \(11^D\equiv31^D\equiv1\bmod M\). For a reducible degree in the surviving congruence class \(30\mid N\), the proof gives
\[
 q^{\max(0,a-H_q-v_q(D))}\le402.
\]
Raise the bases to \((q-1)D\). The odd-prime lifting formula computes the two valuations of the resulting powers minus one. Raise the shallower base to a further power of \(q\) to put both at depth \(H_q+v_q(D)\). Their values are 1 modulo \(M\), and the first base generates all residues 1 modulo the corresponding product of \(M\) and a power of \(q\). The resulting common power has order divisible by the left side above. The cyclic correlation identity forces this order to divide the lcm of two periods at most 402 and 358. A prime power in that lcm divides one of the periods. [Lifting](CunninghamJonesLocalExponentLift.lean) · [Common power](CunninghamJonesLocalMultiplierHeight.lean) · [Arbitrary return exponent](CunninghamJonesPrimeCofactorReturn.lean)

Use the Carmichael exponent of the cofactor for \(D\). It is the lcm of the local exponents at the prime powers \(\ell^e\) dividing \(M\). A positive power of \(q\) dividing this lcm therefore divides one local totient, hence \(\ell-1\) since \(q\ne\ell\). This yields one prime carrying the entire excess power. The previously classified exceptional degree 9 satisfies the exponent bound directly. [Carmichael calculation](CunninghamJonesCarmichaelPrimeLinks.lean) · [Earlier fourth-parameter congruence](JonesReflectedParameters.md) · [Circulant multiplier background](https://doi.org/10.1016/j.disc.2011.01.005)

## Verification

A separate exact computation enumerated both cyclic subgroups in each of 1,936 localizations, checking the common order and the cofactor-exponent calculation. At degree 5,018,429 the prime factors of the degree itself are 13, 83 and 4,651. Neither a common Frobenius inversion at 19 nor the earlier common-order divisibility test excludes this case. The pinned and live DeepMind source matched. The searches covered the fourth parameter, local exponent restrictions, Wieferich congruences, and largest prime factors in DeepMind, Open Math Agents, Left to Solve, and the personal notebook and pending proofs. The existing Wieferich discussions in the notebook concern base-two lifts for integer-chain prefix divisors. [Formalization issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

Lean 4.33.1 rebuilt and independently kernel-replayed all 31 notebook modules. All 282 recursively resolved Formal Conjectures sources matched the pin. The 106 axiom reports covered 29 named comparisons. Two reports were axiom-free and all others used only `propext`, `Classical.choice`, and `Quot.sound`.

From the pinned Formal Conjectures Lake environment, pass `CunninghamJonesLargestPrimePowers` to the [focused notebook replay](../../README.md#replay).

Codex assisted with the formalization.
