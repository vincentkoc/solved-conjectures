# Nearly full factorial images at every start below the two-fifths scale

Let \(D_p(a,H)\) count the distinct residues of \(a!,\ldots,(a+H)!\) modulo \(p\), where \(1\le a\) and \(a+H<p\). The window contains \(H+1\) positive indices. For every \(0<\gamma<1/5\) and real \(u\) with \(u+\gamma<2/5\), a set of rational primes of relative natural density one satisfies, simultaneously at all valid starts and all spans \(H\le p^u\),
\[
 D_p(a,H)\ge H(1-p^{-\gamma}).
\]
Equivalently the worst relative deficit at each such span is at most \((1+H p^{-\gamma})/(H+1)\). The formal maximum uses zero for an empty set of valid starts. The denominator in prime density is \(\pi(X)\). In particular every \(u<2/5\) permits a positive error exponent. For \(u=3/8\), one may take \(\gamma=1/50\). The earlier worst-start bound required \(u<1/3\). [Power range](Erdos478TwoFifthsWindows.lean) · [Literal maximum and example](Erdos478CanonicalTwoEndpointWindows.lean) · [Earlier cube-root range](UniformFactorialWindowImages.md)

The additive one matters. At \(p=11,\ H=2\) the largest relative deficit is exactly \(1/3\), attained for instance at \(a=2\), where \(2!\equiv4!\). Larger spans can still contain a repeated pair while the relative deficit tends to zero. The positive-index remainder map here is exactly the one in [DeepMind's pinned Erdős 478](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean). The limit \(1-1/e\) for its image divided by \(p\) along all primes remains open.

## Cancellation at both endpoints

Represent a collision by its lower index \(i\) and upper index \(i+k\). For a second collision starting at \(i+t\) of length \(\ell\), put \(A=\{1,\ldots,k\}\), \(B=\{t+1,\ldots,t+\ell\}\), \(U=A\setminus B\) and \(V=B\setminus A\). Write \(P_S(X)=\prod_{j\in S}(X+j)\), \(F=P_A-1\), and \(G=P_B-1\). These are the original translated gap polynomials, so the earlier common-root valuation bound applies to their original integer resultant.

At every complex root \(z\) of \(F\), cancellation gives \(G(z)P_U(z)=P_V(z)-P_U(z)\). Further, the product of \(P_U(z)\) over all roots of \(F\), counted with multiplicity, has norm one. For each \(j\in U\), this follows by evaluating \(F(-j)=-1\); multiplying the identities gives the assertion. The earlier root-location lemma puts \(z\) within distance one of a negated integer in \([0,k]\). If \(k,t+\ell\le h,\ t\le r\), and \(|k-t-\ell|\le r\), then \(|U|\le2r,\ |V|\le r\). Thus
\[
  |\operatorname{Res}(F,G)|\le [\,2(h+1)^{2r}\,]^k .
\]
The exponent now uses the displacement of the endpoints; the earlier two-root bound used \(k\ell\). The cancellation covers nested, crossing and disjoint intervals. [Shared factors](Erdos478SharedIntervalFactors.lean) · [Unit norm](Erdos478EndpointRootUnits.lean) · [Short-factor sizes](Erdos478ShortEndpointFactors.lean) · [Resultant bound](Erdos478LocalizedGapResultant.lean)

There are at most \(h(r+1)(2r+1)\) allowed length-and-offset signatures. The certificate \(C(h,r)\) multiplies their absolute resultants, using 1 for a signature paired with itself. All factors are positive by translated-gap irreducibility. Each distinct first index with the same signature contributes another factor of \(p\) by the modular common-root theorem. This theorem is the earlier notebook formalization of a bound of Gómez, Gutiérrez, Ibeas and Sevilla. [Certificate and signature bound](Erdos478EndpointCertificate.lean) · [Signature multiplicities](Erdos478SignaturePowers.lean) · [Common factors of resultants modulo p](https://doi.org/10.1017/S0004972708001275)

Partition both window coordinates into boxes of integer width \(r\ge1\). Each of the \(E\) unordered collisions is one point in the endpoint grid. If two distinct points occupy the same cell, orient them by increasing lower index. The first lower index and the signature determine the second point. Outside the set of all second points so decoded, each cell contains at most one collision. Consequently, simultaneously for \(h\ge H\),
\[
 H+1-D_p(a,H)\le E\le(\lfloor H/r\rfloor+1)^2+v_p(C(h,r)).
\]
[Decoding a same-cell pair](Erdos478EndpointWitnessCover.lean) · [Grid bound](Erdos478BoxedCollisionEnergy.lean) · [Window loss](Erdos478TwoEndpointWindowLoss.lean)

## Cost over the primes

For \(h,r\ge1\) the certificate bound gives \(\log C(h,r)\le18h^2r^3\log(h+1)\). Sum \(v_p(C(h,r))/(h^2r^3)\) over the dyadic spans and widths through \(p\), with the upper span doubled to cover intermediate lengths. The sum of these masses over primes through \(X\), weighted by \(\log p\), is at most \(216(\log X)^3/(\log 2)^2\). For each fixed \(c>3\), ordinary density one of the primes have their mass times \(p\) at most \((\log p)^c\). [Weighted cost](Erdos478EndpointValuationBudget.lean) · [Dyadic grid](Erdos478EndpointDyadicGrid.lean) · [Prime count](Erdos478EndpointPrimeCount.lean) · [Ordinary density](Erdos478EndpointPrimeDensity.lean)

On this set, any real width \(1\le T\le p\) with \(T^5(\log p)^c\le p\) gives
\[
 E\le 1+8H/T+20(H/T)^2.
\]
In particular the relative loss is at most \(1/(H+1)+8/T+20H/T^2\). For any sequence of valid windows on these primes with \(H,T\to\infty\) and \(H/T^2\to0\), the image divided by \(H+1\) tends to one. The power theorem chooses \(T=p^v\) with \(\max(\gamma,(u+\gamma)/2)<v<1/5\) and absorbs both error terms. [Physical width](Erdos478PhysicalEndpointWidth.lean) · [Finite calibration](Erdos478CalibratedWindowLoss.lean) · [Moving windows](Erdos478MovingEndpointWindows.lean) · [Power calibration](Erdos478TwoFifthsCalibration.lean)

## Comparison and replay

Klurman and Munsch use gap polynomials to study short factorial images and the average global deficit. The earlier all-start notebook result charged pairs of collisions using their lower endpoints. Another two-fifths result concerns a prescribed union of Farey windows. Here both endpoints localize the original resultant, and the window may begin at any admissible positive index. Historical priority of the exponent in this worst-start formulation is unestablished. [Klurman–Munsch](https://www.numdam.org/articles/10.5802/jtnb.974/) · [Earlier worst-start estimate](https://github.com/vincentkoc/solved-conjectures/pull/490) · [Farey-window result](https://github.com/vincentkoc/solved-conjectures/pull/560)

The live DeepMind search found the statement issue and its formalization. Left to Solve and Open Math Agents were checked for the parent target and matching window estimates; the two OMA results concern a conditional reduction and a complement identity. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [Host formalization](https://github.com/google-deepmind/formal-conjectures/pull/5229) · [Left to Solve](https://www.lefttosolve.com/p/Erdos478.erdos_478) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/73139) · [OMA complement](https://github.com/lefttosolve2/open-math-agents/pull/73610)

An independent integer determinant calculation checked the localized resultant identity in 5,915 interval configurations. The localized upper bound was strictly smaller than the previous one in 2,135 of them. A second calculation verified the grid and valuation inequalities in 146,971 width tests on 35,683 positive windows at primes below 180. Of those width tests, 937 had two collisions in a common cell.

From the pinned Lean 4.33.1 checkout, with `NOTEBOOK` pointing at this notebook, run the following command.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos478CanonicalTwoEndpointWindows
```

The clean replay rebuilt 113 notebook modules and checked each compiled object by its exact module name. All 18 new objects matched the strict development build byte for byte. The 52 new declarations and four earlier comparison declarations used only `propext`, `Classical.choice` and `Quot.sound`. Thirteen typed checks compared scope, endpoints, rates and membership against the pinned definitions. The separate replay of the canonical host module reproduced its pinned object and isolated the host statement’s existing `sorryAx`.
