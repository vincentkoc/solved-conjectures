# Irreducibility in two degree families at the fourth Jones parameter

Put \(P_j=342+x+\cdots+x^j\). For every \(a\ge0\), **both \(P_{30\cdot3^a-1}\) and \(P_{30\cdot5^a-1}\) are irreducible over \(\mathbb Q\)**. There is also a finite test covering every positive degree with \(j+1\) supported on \(2,3,5\). If such a \(P_j\) is reducible, either \(j=9\) or
\[
 j+1=30\cdot2^a3^b5^c,\qquad 0\le a\le13,\quad 0\le b\le5,\quad 0\le c\le3.
\]
Thus the all-degree assertion on this smooth family, apart from the known reducible \(P_9\), is equivalent to irreducibility at 336 explicitly specified degrees. Some of these degrees are already excluded by the two families above. The largest degree in the box is 7,464,959,999. The previous result imposed the congruence \(30\mid j+1\) away from \(j=9\). [Lean statements](CunninghamJonesFourthSmoothRays.lean) · [Previous fourth-parameter restriction](JonesReflectedParameters.md) · [Exceptional degrees](ExceptionalJonesParameters.md)

The constant is \(2(2^9+1)/3=342\), corresponding to chain lengths 6 and 7 in the polynomial construction. Jones's Conjecture 4.1 predicts that degree 9 accounts for the only reducible specialization in its prescribed range at this parameter. The result here leaves the other surviving degrees open. DeepMind's two canonical predicates concern prime integer seeds and require the very next term to be nonprime. Neither prime-seed infinitude statement follows from the polynomial result. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned integer-chain declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

## A restriction on the order of a multiplier

Suppose \(30\mid N=j+1\) and \(P_j\) is reducible. Take monic integral factors \(A,B\) with constant coefficients 18 and 19. Reverse \(B\), multiply by \(A\), fold modulo \(x^N-1\), and subtract \(1+x+\cdots+x^{N-1}\). The integral cyclic coefficient vector \(H\) satisfies \(HH^*=341^2\), \(H_0=17\) and \(H_{-1}=18\), where the involution sends \(x\) to \(x^{-1}\). When \(N\) is coprime to \(341=11\cdot31\), let \(t\) be any common power of 11 and 31 modulo \(N\). The substitution \(x\mapsto x^t\) sends \(H\) to a signed cyclic translate. The proof lifts separately modulo \(11^2\) and \(31^2\), then uses the fact that an integral vector with squared norm one has just one nonzero coefficient. Common multipliers for integral circulant weighing matrices are classical. [Cyclic witness](CunninghamJonesFourthCyclicWitness.lean) · [Integral multiplier proof](CunninghamJonesCyclicMultiplierTranslation.lean) · [Arasu and Nabavi](https://doi.org/10.1016/j.disc.2011.01.005)

The affine permutation on the coefficient positions preserves their squares. The periods \(u,v\) of the two marked adjacent positions satisfy \(17^2u\le341^2\) and \(18^2v\le341^2\). In particular \(u\le402\) and \(v\le358\). At time \(\operatorname{lcm}(u,v)\) the difference of the two returned positions gives \(t^{\operatorname{lcm}(u,v)}=1\bmod N\). This obstruction applies to arbitrary \(N\) satisfying the stated hypotheses. [Period theorem](CunninghamJonesFourthMultiplier.lean)

For \(N=30\cdot2^a3^b5^c\), use \(t=31^2=961\). Powers of \(11^2=121\) cover the principal residues \(1\bmod120\) modulo \(4N\), by prime-power lifting and counting. In particular 961 is a common multiplier modulo \(N\). For \(E=\operatorname{lcm}(1,\ldots,402)\), Lean's kernel computes \(961^E\ne1\) modulo each of \(2^{15},3^7,5^5\). These three obstructions give the finite box. [Common power](CunninghamJonesFourthSmoothMultiplier.lean) · [Kernel computations](CunninghamJonesFourthPeriodObstructions.lean)

For the two infinite families, Frobenius and common-order certificates cover the initial degrees except 749. Here \(749=7\cdot107\). In characteristic 3 or 19 the degree of a divisor of the relevant repunit is \(0\) or \(6\bmod53\). The sixth-degree cyclotomic factor at 7 is irreducible in both characteristics, and the factors at 107 and 749 have degrees divisible by 53. Reducing the complementary integral factors at the two different primes would force their degree sum to be \(0,6\), or \(12\bmod53\), whereas \(749\equiv7\bmod53\). [Initial degree certificates](CunninghamJonesFourthInitialRays.lean) · [Degree 749](CunninghamJonesFourthSevenTimes107.lean)

## Verification

The pinned and live DeepMind source blobs agreed. The issue and PR searches covered the arXiv problem, Jones multipliers, cyclic autocorrelations and circulant weights. The matching Left to Solve entries concern OEIS sequences and subclaims of integer-chain conjectures. The release and pending notebook comparisons covered the fourth parameter, reflected factors, finite degree cutoffs and quartic factorizations. These searches do not establish historical priority. [DeepMind source issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

The independent Lean 4.33.1 replay checked 37 notebook modules and 282 recursively resolved upstream sources. All 68 named declarations appeared among 153 axiom reports, two axiom-free. The other reports used only `propext`, `Classical.choice` and `Quot.sound`.

From the pinned Formal Conjectures Lake environment, pass `CunninghamJonesFourthSmoothRays` to the [focused notebook replay](../../README.md#replay).

Codex assisted with the formalization.
