# Factorial collision laws in opposite prime classes

Let \(S\) be any finite set of integers at least two. At a prime \(p\), record the vector with coordinates
\[
C_k(p)=\#\{j:k+1\le j<p,\ (j-k)!\equiv j!\pmod p\},\qquad k\in S .
\]
Every event on this vector has an ordinary limiting frequency among primes in each reduced class \(a\bmod m\). The denominator counts primes \(p\le X\) in that class. For this fixed \(S\), the following are equivalent.

1. For every \(m\ge1\), every reduced class \(a\), and every event on the joint count vector, its limiting frequencies in \(a\) and \(-a\) are equal.
2. Neither \(3\) nor \(4\) belongs to \(S\).

A single modulus detects either exception. If \(3\in S\) or \(4\in S\), the event \(C_k(p)=k\) for every \(k\in S\) has positive limiting frequency in the class \(1\bmod161\) and zero limiting frequency in \(-1\bmod161\). The law includes composite gap lengths and the empty schedule. The unrestricted asymptotic size of the factorial image in the pinned Erdős problem remains open. [Equivalence and separating event](Erdos478SharpClassReflections.lean.in) · [Canonical factorial interval](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

For example, \(4831\equiv1\bmod161\) is prime. Its three-step upper indices are \(2921,3212,3532\), and its four-step upper indices are \(834,2324,2510,4000\). These lists give three and four distinct roots of the respective monic gap polynomials modulo \(4831\), so they exhaust their roots. At the prime \(643\equiv-1\bmod161\), direct factorial reduction gives one three-step upper index, \(579\), and no four-step upper index.

## Reflection of the joint law

Take the splitting field over \(\mathbf Q\) of all the gap polynomials \(f_k(T)=T(T-1)\cdots(T-k+1)-1\) together with the \(m\)-th cyclotomic polynomial. Beyond a finite cutoff depending on \(S,m\), \(C_k(p)\) is the number of fixed roots of \(f_k\) under a Frobenius element, and its cyclotomic character is \(p\bmod m\). Finite Galois Chebotarev gives the joint frequency. Division by \(1/\varphi(m)\) gives the conditional frequency. The identity element supplies strictly positive mass for complete splitting in the class \(1\). [Joint endpoint counts](Erdos478IntegralEndpointClassLaw.lean.in) · [Conditional spectrum](Erdos478OppositeClassSpectrum.lean.in) · [Checked finite Galois Chebotarev port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a)

For \(k=2\) and for all \(k\ge5\), the gap polynomial splits over the reals. In one complex embedding of the entire joint field, complex conjugation fixes each of these roots and inverts every root of unity. If \(\sigma(\zeta_m)=\zeta_m^a\) and \(c\) denotes complex conjugation, then \((c\sigma)(\zeta_m)=\zeta_m^{-a}\). Thus left multiplication by \(c\) bijects the two cyclotomic fibres and preserves every fixed-root count at once. This argument allows arbitrary intersections among the splitting fields. [Reality of the gap polynomials](Erdos478CubicGapIndependence.lean) · [Simultaneous complex conjugation](Erdos478CyclotomicComplexInvolution.lean.in) · [Bijection of the fibres](Erdos478ReflectedClassFibres.lean.in)

The cubic has discriminant \(-23\). For the quartic, write \(f_4=(T^2-3T+1)^2-2\). Complete splitting gives \(s^2=2\) and roots of both quadratics \(T^2-3T+1\pm s\). Their discriminants \(5+4s\) and \(5-4s\) are squares with product \(-7\). For odd primes \(p\equiv-1\bmod161\), quadratic reciprocity excludes both \(-23\) and \(-7\) as squares. Thus no sufficiently large prime in this class can satisfy the simultaneous complete event when either exceptional length occurs. [Cubic discriminant, quartic factorization and reciprocity](Erdos478SmallGapSquareObstructions.lean)

Klurman and Munsch use roots of factorial-gap polynomials in their work on missing factorial residues. Real splitting, complex conjugation and Chebotarev supply the underlying ingredients here. The contribution is the necessary and sufficient condition for reflection of all joint endpoint events, including a common witness modulus for both failures. Historical priority for this application is unestablished. [Klurman and Munsch](https://doi.org/10.5802/jtnb.974) · [Earlier factorial pattern law](FactorialPatternLaw.md) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750)

The OMA reduction expresses the unrestricted limit in terms of the density of omitted residues. Its merged H1 proves the complement-counting and prime-filter step. [Oceanswave’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/73139) · [H1 proof](https://github.com/lefttosolve2/open-math-agents/pull/90980)

## Replay

In the pinned Formal Conjectures Lake environment, use the supplemental runner with target `opposite-residue-classes`. The independent qualification covered 423 modules, 706 resolved import edges and 275 pinned external modules. The kernel checked 423 modules afresh and inherited 0 exact dependency-closed checks. Each of the seven new objects matched its strict development build byte for byte. The compiler inventory and named axiom audit covered 40 declarations owned by the new modules and 12 prerequisites. All 16 typed scope comparisons passed. The new declarations use only the standard axioms. The separately compared canonical limit retains its original placeholder. [Replay script](replay-natural-density)
