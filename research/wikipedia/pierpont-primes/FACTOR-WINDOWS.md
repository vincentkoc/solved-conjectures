# Prime-free blocks in the Pierpont exponent grid

Write $V(a,b)=2^a3^b+1$. Given any finite list of exponent offsets $(a_i,b_i)$, any number $r$ of requested factors, any bound $B$, and any positive stride $D$, there are $n\ge0$ and $L>0$, both multiples of $D$, with the following property. One can assign $r$ primes greater than $B$ to each offset, all distinct across the entire list. Every prime assigned to $i$ divides
$$
V(a_i+1+n+Lu,\ b_i+1+n+Lv)
$$
for every pair of nonnegative integers $u,v$. For $r\ge2$ this gives composite values throughout every such translated pattern. Taking offsets $(i,i+1)$ and $u=v$ gives arbitrarily long blocks along the ray $V(k,k+1)=3\cdot6^k+1$, with $\gcd(k,k+1)=1$. [Finite patterns, squares and the coprime ray](PierpontPrescribedPatterns.lean)

**Effective gaps.** For every $H,A,B\ge0$, an $H\times H$ block of composite values starts at exponents $(a,b)$ with
$$
 A<a\le A+6^{H^3}+1,\qquad B<b\le B+6^{H^3}+1.
$$
On the coprime-exponent ray, a block of $H$ consecutive composite values starts at some $A<a\le A+6^{H(H+1)}+1$. These explicit displacements concern compositeness. The lattice period for $r$ prescribed large factors is existential. [Explicit square and ray bounds](PierpontEffectiveGaps.lean)

To add a new factor, fix a seed value $w$ coprime to six. Collect the factors to exclude in a product $Q$ coprime to six. A positive diagonal shift by a multiple of $\varphi(wQ)$ and the running period gives a larger value $w'\equiv w\bmod wQ$. Consequently $w'=wv$ with $v>1$ and $v\equiv1\bmod Q$. A prime factor of $v$ avoids every prime in $Q$. Induction assigns a fresh prime above all earlier choices, then refines the period so each previously assigned prime persists under independent shifts in either exponent. For the effective gap, one can instead preserve each entire seed as a proper divisor. The product of their totients gives a common period with the displayed bounds. [Fresh factors](PierpontProgressionFactors.lean) · [Simultaneous assignments](PierpontSimultaneousFactors.lean) · [Effective period](PierpontCompositePeriod.lean)

Gleason discusses the infinitude question for primes of this form. Along a single fixed diagonal the values form a binary recurrence. The classical results on large prime factors of nondegenerate binary recurrences apply to individual terms. Here the witnesses are assigned simultaneously to a finite pattern and persist on a full exponent lattice. The pinned conjecture asks for infinitely many **prime values** and remains open. PetrouilFan’s OMA reduction assumes infinitely many primes of the form $6^a+1$ and proves their inclusion among the Pierpont primes. [Gleason, p. 191](https://doi.org/10.2307/2323624) · [Stewart on prime factors of recurrences](https://doi.org/10.1515/crll.1982.333.12) · [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/PierpontPrime.lean) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/153772) · [Transfer proof](https://github.com/lefttosolve2/open-math-agents/pull/154000)

From the pinned Formal Conjectures Lake environment, run `lake env python3 "$runner" PierpontEffectiveGaps`, where `runner` points to the [notebook replay script](../../../scripts/replay-research). Independent replay rebuilt the original canonical module and all six notebook modules on Lean 4.33.1. All seven objects passed kernel replay. The 15 named axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. [Original predicate comparison](PierpontFreshFactors.lean)
