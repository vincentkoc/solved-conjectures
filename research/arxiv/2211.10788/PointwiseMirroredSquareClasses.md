# Pointwise square classes on the Hosoya diagonals

Let \(U_n=F_n+L_{n+1}\) and \(V_n=F_n+L_{n-1}\). Fix \(H\ge1\) and choose either sequence \(W=U,V\). At **every sufficiently large centre** \(m\), the \(H\) positive integers
\[
  W_{m-h}W_{m+h},\qquad 1\le h\le H,
\]
are independent modulo squares. Equivalently, the product belonging to any nonempty selection of radii is nonsquare. There are distinct primes \(p_1,\ldots,p_H\) such that \(p_h\) has odd valuation at exactly one of \(W_{m-h}\) and \(W_{m+h}\). Thus the witnesses occur at \(H\) distinct sites. The threshold can depend on \(H\) and works for both diagonals. [Mirror independence](HosoyaMirroredSquareIndependence.lean) · [Distinct prime representatives](HosoyaMirroredPrimeMatching.lean)

In particular, after deleting any fixed finite set \(P\) of primes, at least \(H-|P|\) different primes still occur with odd multiplicity in that window. The earlier dyadic result applies to arbitrary selections of individual sites, on both diagonals together, outside a quantified set of exceptional starts in a growing window. Here the width is fixed and the selection consists of complete mirror pairs from one diagonal. Every sufficiently late start qualifies. The original question asks whether infinitely many entire terms \(U_n\) are prime. It remains open. [Window bound](HosoyaPointwiseOddPrimeRank.lean) · [Earlier dyadic result](https://github.com/vincentkoc/solved-conjectures/pull/201) · [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching, Flórez, Luca, Mukherjee and Saunders](https://arxiv.org/abs/2211.10788)

Both sequences have determinant \(-11\) at counter zero (physical index 2). Catalan's identity gives
\[
 W_{m-h}W_{m+h}=W_m^2-11(-1)^m(-1)^hF_h^2 .
\]
For positive radii, the numbers \((-1)^hF_h^2\) are nonzero and distinct. The only duplicated positive Fibonacci value has indices 1 and 2, of opposite parity. After fixing the parity of \(m\), each nonempty product is \(P(W_m)\) for a monic polynomial \(P(X)=\prod_h(X^2+c_h)\) with distinct nonzero integer constants \(c_h\). Each quadratic has a simple complex root shared by none of the other factors. An elementary Runge argument now excludes square values of \(P\) at every sufficiently large integer input. The polynomial part of its square root has bounded denominators and the remaining error tends to zero. The finitely many choices of radii admit a common threshold. [Catalan identity](HosoyaMirroredCatalanIdentity.lean) · [Polynomial argument](HosoyaProductsOfShiftedSquares.lean) · [Integral square gap](../1104.1579/CunninghamJonesIntegralSquareGaps.lean) · [Quadratic Jones application](https://github.com/vincentkoc/solved-conjectures/pull/1154)

For any \(k\) chosen radii, their \(2^k\) subproducts have different parity patterns of prime valuations. At least \(k\) primes therefore occur to odd order across those pairs. Hall's marriage theorem assigns a different such prime to each radius. An odd valuation of a product means exactly one endpoint has odd valuation. Other pairs can also contain the same prime. [Parity count](HosoyaOddSupportDimension.lean) · [Matching](HosoyaMirroredPrimeMatching.lean)

A finite check tested 11,499 nonempty selections on each diagonal, with \(1\le H\le6\) and physical centres \(H+2\le m\le102\). The upper diagonal had no square selections. On the lower diagonal there were two distinct square pairs, \(V_2V_8=2\cdot50=10^2\) and \(V_4V_{12}=7\cdot343=49^2\). The second pair occurs in three tested windows. Both identities also have Lean proofs. [Early exceptions](HosoyaPointwiseOddPrimeRank.lean)

Lean 4.33.1 rebuilt and independently kernel-replayed 11 notebook modules. All 282 recursively resolved upstream sources matched the pinned revision. The same comparison file checked both physical-index formulas and all 43 named declarations before and after the clean build. The 65 axiom reports used only `propext`, `Classical.choice`, and `Quot.sound`. 5 reports were axiom-free.

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaMirroredPrimeMatching)
~~~

Codex assisted with the formalization.
