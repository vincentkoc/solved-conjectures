# The first repeated factorial residue in a uniform sample

Let \(N=p-1\). Choose \(h\) distinct indices uniformly from \(1,\ldots,p-1\), and let \(S_p(h)\) be the probability that their factorials are all different modulo \(p\). This is also the probability that the first \(h\) draws of a uniform random ordering contain no repeat, since their unordered set is a uniform \(h\)-subset. The Lean probability counts those subsets directly.

**For every \(\varepsilon,\delta>0\), the primes at which \(S_p(h)<\delta\) simultaneously for all \(2\le h\le N\) with \(h\ge\varepsilon N\) have ordinary relative density one in each reduced progression.** For any fixed finite modulus bound the convergence is simultaneous over all its reduced classes. Equivalently, the first repeated factorial residue occurs after a vanishing fraction of the indices in this two-level probability statement. The outer measure counts primes in the given class. The inner denominator is \(\binom{p-1}{h}\). [Density-one quantiles](Erdos478SublinearBirthdayQuantiles.lean.in) · [Literal sample probability](Erdos478FactorialBirthdaySamples.lean) · [Pinned factorial image](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## Quantitative scale

Fix \(0<c<1\), \(0<A<(1-c)^2/2\), and \(D=\lceil cK/\log K\rceil\). For all sufficiently large \(K\), then any \(M\), then all sufficiently large \(X=X(c,A,K,M)\), more than \(1-\exp(-AK/\log K)\) of the primes \(p\le X\) in **each reduced class** modulo \(1\le m\le M\) satisfy the following inequalities simultaneously for every \(t\ge0\) and \(2\le h\le N\):
\[
h-1\ \ge\ \frac{tN}{\sqrt D}\quad\Longrightarrow\quad S_p(h)\le e^{-t^2}.
\]
In particular \(c=9/10,\ 0<A<1/200,\ t=2\) gives a collision probability greater than \(98\%\). For fixed \(t>0\), the sufficient sampling fraction is of order \(\sqrt{\log K/K}\). This is an upper bound on the time to a collision. A full Rayleigh limit for the actual factorials would also require a lower bound for survival. [Two-unit bound](Erdos478NaturalBirthdayQuantiles.lean.in) · [Reduced-class transfer](Erdos478DyadicBirthdayScale.lean.in) · [Earlier factorial-deficit theorem](ReducedClassFactorialDeficits.md)

## The finite inequality

For any map on \(N\) elements with \(m\) distinct values let \(D_0=N-m\). Choose any \(d\le\min(D_0,\lfloor N/2\rfloor)\). Without any arithmetic assumption, for \(2\le h\le N\) the probability of sampling distinct images satisfies
\[
 S(h)\ \le\ \left(1-\frac{h(h-1)}{N(N-1)}\right)^d
 \ \le\ \exp\left(-\frac{d\,h(h-1)}{N(N-1)}\right).
\]
The deficit here is computed from the whole image. No assumption that its nontrivial fibers are disjoint pairs is required. [Finite sample bound](Erdos478FiniteBirthdayTail.lean) · [Marked-pair comparison](Erdos478DistinguishedBirthdayPair.lean) · [Product estimate](Erdos478BirthdayProductBound.lean)

There is also an exact extremal count before the probability estimate. If the fibers have sizes \(n_1,\ldots,n_m\), the number of collision-free \(h\)-subsets is the coefficient of \(x^h\) in \(\prod_i(1+n_ix)\). Write \(N=qm+r\), \(0\le r<m\). At fixed positive \(m\) and \(N\), every coefficient is maximized **simultaneously** by
\[
 (1+qx)^{m-r}(1+(q+1)x)^r.
\]
Balanced fibers attain equality. Moving one item from a fiber of size \(a\) to one of size \(b\le a-2\) adds \((a-b-1)x^2\) times the product of the other factors. Padding with empty labels and balancing gives the universal envelope \((1+x)^{N-2d}(1+2x)^d\). A derivative inequality for the remaining factors shows that each additional pair removes at least the fraction \(h(h-1)/(N(N-1))\) of the surviving samples. In the prime application the upper endpoints of the certified gaps in \((K,2K]\) all exceed \(K\), which provides \(2D\le N\) at the same primes. [Representatives in each fiber](Erdos478InjectiveFiberSelections.lean) · [Coefficient identity](Erdos478CollisionFreeSubsetCounts.lean) · [Balanced maximum](Erdos478ExtremalFiberPolynomial.lean) · [Envelope from the actual image](Erdos478SharpBirthdayEnvelope.lean)

Birthday sampling without replacement and balancing elementary symmetric polynomials are classical. He and Ottolini treat collision counts in random decks with repeated labels. This application combines the finite extremal bound with the checked arithmetic of the full positive factorial interval in reduced prime classes. Historical priority for this application is unestablished. The limit of the full factorial-image proportion in Erdős 478 remains open. [He and Ottolini](https://arxiv.org/abs/2108.07355) · [Canonical host discussion](https://github.com/google-deepmind/formal-conjectures/issues/750)

## Replay

In the pinned Formal Conjectures Lake environment use the supplemental target.

```bash
lake env python3 "$notebook/research/erdos/478/replay-natural-density" --target factorial-birthday-quantiles
```

Lean 4.33.1 independently kernel-replayed 447 modules across 741 imports, including 275 modules from the pinned analytic port. Clean compilation reproduced all 13 new objects byte for byte. The independent audit checked 52 new declarations, fourteen prerequisites and the pinned host statement. Fifteen typed comparisons checked the original factorial image, both probability denominators, extremal histograms, the dyadic constants and the simultaneous sample- and class-size quantifiers. Only the separately compared upstream statement carries its placeholder axiom. [Replay script](replay-natural-density) · [Pinned analytic port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a)
