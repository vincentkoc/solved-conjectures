# A binary degree family and odd cofactors at the fourth Jones parameter

For **every** \(a\ge0\), the polynomial
\[
  P_{30\cdot2^a-1}(x),\qquad P_j(x)=342+x+\cdots+x^j,
\]
is irreducible over \(\mathbb Q\). Together with the ternary and quinary families this settles the three coordinate axes of the earlier box of candidates with 5-smooth successor. The result also gives irreducibility at every degree
\[
  j=30\cdot 2^a3^b5^c M-1
\]
with \(a\ge11,\ b,c\ge0,\ M>0,\ \gcd(M,30\cdot341)=1\), when every prime divisor of \(M\) is \(3\bmod4\). There is no bound on the number or multiplicities of these primes. The general fourth parameter and both prime-seed infinitude conjectures remain open. [Binary ray](CunninghamJonesFourthBinaryRay.lean) · [Arbitrary odd cofactors](CunninghamJonesFourthOddCofactors.lean) · [Earlier finite box](FourthSmoothPeriods.md) · [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7)

## The orbit obstruction

Let \(N=j+1\), suppose \(61,440\mid N\) and \(\gcd(N,341)=1\). If some common power of 11 and 31 modulo \(N\) is \(961\bmod61,440\), then \(P_j\) is irreducible. Suppose otherwise. The two monic factors would have constants 18 and 19. Reverse the second factor, multiply by the first and subtract one from each coefficient of the resulting length-\(N\) vector. The squared entries have total 116,281. A signed translation under the common multiplier makes the squares invariant under an affine permutation. Its center in the quotient modulo 61,440 is obtained from the weighted first moment, since the total weight is invertible there. [Reflected vector](CunninghamJonesReflectedMarkMass.lean) · [First moment and iterates](CunninghamJonesAffineOrbitMarks.lean) · [Cyclic multiplier theorem](CunninghamJonesCyclicMultiplierTranslation.lean)

If \(c\) is the center, the \(k\)-th iterate of position \(i\) is congruent to \(i+960k(i-c)\bmod61,440\). In a block of width below 960, distinct starting positions occupy disjoint sets of residues. Charge each observed coefficient at least 64 copies of its square if \(i-c\) is odd, 32 if \(i-c\equiv2\bmod4\), and one otherwise. For the first and last 28 coefficients this gives a single joint energy bound. The reflected product fixes \(19x+18y\) for the next pair of coefficient values. Enumerating the integer solutions within the remaining budget exhausts all possibilities. [Disjoint orbit count](CunninghamJonesMarkedOrbitBudget.lean) · [Endpoint budget](CunninghamJonesOrbitEndpointBudget.lean) · [Finite certificate](CunninghamJonesFourOrbitCertificates.lean)

For the smooth factor, 961 is a common power and the order of 11 modulo 64 is 16. Hence if one odd \(D\) gives \(11^{16D}\equiv31^{2D}\equiv1\bmod M\), taking the \(D^{32}\)-th power preserves the residue \(961\bmod61,440\) and joins the two powers on the coprime cofactor \(M\). Every prime power \(q^e\) with \(q\equiv3\bmod4\) supplies the odd return exponent \(q^{e-1}(q-1)/2\) for a squared unit. This proves the stated arbitrary-cofactor family. [Extension calculation](CunninghamJonesOddMultiplierExtension.lean) · [Odd local returns](CunninghamJonesOddReturnCofactors.lean)

## The short binary exponents

For \(a\le10\), complementary factor orders and Frobenius inversion handle all cases apart from \(j=1919,3839\). At \(3839=11\cdot349\) each complementary degree is 0 or 10 modulo 87 by reduction in characteristics 2 and 19. Their sum is 11 modulo 87. At \(1919=19\cdot101\), reduction at 2 puts the degree of the factor with constant 19 in classes 0 or 18 modulo 25. Here \(P_j(1)=2261\) is divisible by 19 exactly once. Thus at least one integral factor is a unit at 1 modulo 19. Removing the factor \(x\) from the reduction with zero constant term, every remaining irreducible constituent of that unit-at-1 factor has degree divisible by 25. This forces the degree of the constant-18 factor, or the degree of the constant-19 factor minus one, to be divisible by 25. Both alternatives contradict the characteristic-two residues and the degree sum. [Ramified characteristic](CunninghamJonesRamifiedRepunit.lean) · [Two degree certificates](CunninghamJonesBinaryResidueTables.lean) · [Initial cases](CunninghamJonesFourthBinaryInitial.lean)

## Verification

An independent coefficient enumeration visited 1,689, 1,326, 1,316 and 1,636 states for centers \(0,1,2,3\bmod4\). The first empty layers occurred at steps 22, 24, 23 and 27. A separate check verified 666 mixed-modulus common powers, including cofactors with repeated primes. The pinned and live DeepMind source had the same blob. Checks of the host indexes and the notebook's released and pending results covered the binary degrees, common multipliers, ramification and reflected orbit budgets. The pinned DeepMind predicates require primality of every integer prefix term and nonprimality at the next one. The polynomial theorem treats the fourth parameter in Jones's paper. [Pinned predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Source issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

Lean 4.33.1 rebuilt and independently kernel-replayed all 47 notebook modules. All 282 recursively resolved Formal Conjectures sources matched the pin. The 161 axiom reports covered 53 named comparisons. Five reports were axiom-free and the others used only `propext`, `Classical.choice`, and `Quot.sound`.

From the pinned Formal Conjectures Lake environment, pass `CunninghamJonesFourthOddCofactors` to the [focused notebook replay](../../README.md#replay).

Codex assisted with the formalization.
