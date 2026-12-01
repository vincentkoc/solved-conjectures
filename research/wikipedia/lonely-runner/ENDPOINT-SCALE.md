# How close random integer runners come to the antipode

Fix $d\ge2$ and sample an ordered tuple of **distinct** positive integer speeds from $[1,N]$ uniformly. The denominator is the count of these tuples. Write $\delta(v)$ for the supremum, over one common time, of the smallest distance of any runner from zero on the unit circle. This is the literal upstream `deltaTuple`. With $D(v)=1/2-\delta(v)$ and integer $H=H(N)\ge3$ eventually, the endpoint window has two limiting frequencies:

| Condition as $N\to\infty$ | Limiting fraction with $D(v)<1/H$ |
| --- | --- |
| $N/H^{d-1}\to0$ | $1/(2^d-1)$ |
| $H^{d-1}/N\to0$ | $1$ |

The fraction with $D=0$ itself tends to $1/(2^d-1)$. The event is equivalent to all speeds having the same $2$-adic valuation. Thus the positive deficits have scale $N^{-1/(d-1)}$ in the sense of the two displayed limits. The limiting distribution at a fixed multiple of that scale remains undetermined here. These statements concern the distribution of the original supremum over integer speeds. The pointwise lonely runner conjecture remains open. [Original declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/LonelyRunnerConjecture.lean) · [Two regimes and exact atom](RunnerHalfScaleLaws.lean)

### Finite counts

Even allowing repeated speeds, for $H\ge3$ the count of $0<D<1/H$ satisfies
$$
H^{d-1}\#\{0<D<1/H\}\le d N(2N+1)(24N)^{d-1}.
$$
For $H\ge1$, the opposite tail satisfies
$$
\#\{D\ge1/H\}\le 2d(24d)^{d-1} H^{d-1}N^{d-1}.
$$
These bounds also apply to distinct tuples. Removing repeated speeds costs at most $d^2N^{d-1}$ tuples. For $H>4N$, $H\ge3$, the window contains precisely the exact antipodes. [Small positive deficits](RunnerNearMissCount.lean) · [Large deficits](RunnerWideWindow.lean) · [Repeated-speed count](RunnerDistinctBox.lean)

For the first inequality choose a fastest speed $P$. Moving its phase to an odd numerator $a$ over $2P$ gives a common coordinate system in which every speed $v_i$ satisfies $H|av_i-b_iP|\le4P$ for some odd $b_i$. A positive deficit forces a nonzero error. With $g=\gcd(a,P)$ this requires $Hg\le4P$. Counting the permitted speeds for each remaining coordinate gives $H\,\#\{\text{permitted speeds}\}\le24P$. Summing over the fastest coordinate and the possible $P,a$ gives the first bound. If all errors vanish the common time gives exact antipodes. Conversely, a sufficiently fine grid forces zero errors at an exact antipode and hence equal $2$-adic valuations. If $A_d(N)$ counts exact hits with repetitions, then $A_d(N)=\lceil N/2\rceil^d+A_d(\lfloor N/2\rfloor)$, which yields $A_d(N)=N^d/(2^d-1)+O_d(N^{d-1})$. [Rational certificates](RunnerFastestCertificate.lean) · [Residue fibres](RunnerCompatibleSpeeds.lean) · [Dyadic recursion](RunnerDyadicCells.lean) · [Explicit error](RunnerAtomCount.lean)

For the second inequality suppose there is no nonzero integer relation $\sum a_iv_i=0$ with $|a_i|\le2M$. Orthogonality of circle characters then factors the mean of a product of squared Fourier polynomials along the orbit into one-dimensional means. Use alternating tent coefficients $c_j=(-1)^j\max(0,M-|j-M|)$ for $0\le j\le2M$. Their mass $B=\sum c_j^2$ is at least $M^3/8$. Multiplication by $1+\exp(2\pi i v_i t)$ in a single coordinate replaces $c_j$ by $c_j+c_{j-1}$, with squared mass at most $2M+1$. Comparing the weighted integral of the sum of squared chord lengths with the total mass gives a common time with $M^2\sum_i |1+\exp(2\pi i v_it)|^2<25d$. Jordan's sine inequality now gives $\delta(v)\ge1/2-5d/(4M)$. [Product Parseval](RunnerProductSquares.lean) · [Chord moments](RunnerKernelMoments.lean) · [Short-relation estimate](RunnerShortRelationBound.lean)

Set $M=2dH$. Any remaining tuple lies on a primitive integer relation plane. If $A$ is the largest absolute coefficient, deleting that coordinate leaves a surjective congruence map modulo $A$, by Bézout. Exactly one $A$th of the residue vectors lie in its kernel. The deleted coordinate is determined by the integral equation. For $A\le N$, one plane therefore contains at most $(2N)^{d-1}/A$ tuples. Grouping the planes by $A$ and the pivot position gives the stated upper tail. [Primitive normalization](RunnerPrimitiveRelations.lean) · [Congruence map](RunnerResidueHyperplane.lean) · [Plane bound](RunnerPlaneCount.lean) · [Summed bound](RunnerHyperplaneUnion.lean)

Czerwiński proved convergence to full frequency at each fixed positive window. Kravitz’s Theorem 12.3 gives a quantitative version for arbitrary finite speed sets. Alon’s cyclic-group estimates use random generator sets and a common multiplier. Beck and Everett's Theorem 5 describes the obstruction by short relations, with a flatness constant, and also allows shifts. The Fourier argument above proves its unshifted estimate directly. The finite tail bounds and endpoint mass give the displayed shrinking-window conclusions. [Czerwiński](https://arxiv.org/abs/1102.4464) · [Kravitz, §12](https://escholarship.org/content/qt3wx931fh/qt3wx931fh.pdf#page=24) · [Alon, §3](https://www.tau.ac.il/~nogaa/PDFS/colcayley2.pdf) · [Beck–Everett](https://arxiv.org/abs/2609.06259)

### Lean comparison

Replay `RunnerHalfScaleLaws` in the pinned Lake environment. The following comparison uses the original supremum and checks the sample space, including injectivity and the strict threshold.

```lean
import RunnerHalfScaleLaws

/-! Literal comparison of the speed box, distance threshold and upstream loneliness supremum. -/

set_option pp.fullNames true

open Finset Filter Topology LonelyRunnerConjecture LonelyRunnerConjecture.HalfScale

example {k : ℕ} (v : Fin k → ℤ) : deltaTuple v =
    sSup {d : ℝ | ∃ t : AddCircle (1:ℝ), ∀ i,d≤dist (v i • t) 0} := rfl

example (k N H : ℕ) (v : Fin k → ℕ) :
    v∈distinctPart (upperWindow k N H) ↔
      (∀ i,1≤v i ∧ v i≤N) ∧ Function.Injective v ∧
        1/2-1/(H:ℝ)<LonelyRunnerConjecture.deltaTuple (fun i => (v i:ℤ)) := by
  classical
  simp only [distinctPart,upperWindow,LonelyRunnerConjecture.HalfScale.box,mem_filter,Fintype.mem_piFinset,mem_Icc]
  tauto

example {k : ℕ} (hk : 0<k) (v : Fin k → ℕ) (hv : ∀ i,0<v i) :
    LonelyRunnerConjecture.deltaTuple (fun i => (v i:ℤ))=1/2 ↔
      ∃ e : ℕ, ∀ i, (v i).factorization 2=e := equality_iff_orders hk v hv

example (k : ℕ) (H : ℕ → ℕ) (hH : ∀ᶠ N in atTop,3≤H N) :
    (Tendsto (fun N : ℕ => (N:ℝ)/(H N:ℝ)^(k+1)) atTop (𝓝 0) →
      Tendsto (fun N : ℕ => ((distinctPart (upperWindow (k+2) N (H N))).card:ℝ)/
        (distinctPart (LonelyRunnerConjecture.HalfScale.box (k+2) N)).card) atTop (𝓝 (1/((2:ℝ)^(k+2)-1)))) ∧
    (Tendsto (fun N : ℕ => (H N:ℝ)^(k+1)/N) atTop (𝓝 0) →
      Tendsto (fun N : ℕ => ((distinctPart (upperWindow (k+2) N (H N))).card:ℝ)/
        (distinctPart (LonelyRunnerConjecture.HalfScale.box (k+2) N)).card) atTop (𝓝 1)) := critical_windows k H hH

#print axioms LonelyRunnerConjecture.HalfScale.near_miss_count
#print axioms LonelyRunnerConjecture.HalfScale.far_count
#print axioms LonelyRunnerConjecture.HalfScale.exact_atom_frequency
#print axioms LonelyRunnerConjecture.HalfScale.critical_windows
```
