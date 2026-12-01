# No nonconstant subprime Fibonacci cycle has two runs

Start with positive integers \(x,y\). Each step adds the two entries, leaves a prime sum unchanged, and divides a composite sum once by its least prime factor. Suppose the pair returns to \((x,y)\) after \(L>0\) steps. Exactly two of the \(L\) successive second entries are even **if and only if** \(x=y\), \(y\) is even, and \(L=2\). The equivalence holds for every return time, including multiples of the least period. [Original recurrence](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1207.5099/SubprimeFibonacci.lean) · [Lean theorem](SubprimeTwoRunOriginal.lean)

Guy, Khovanova and Salazar formulate Conjecture 13 as the exclusion of a nontrivial cycle with two runs, explicitly counting two even terms. For a constant even pair, two steps count the same term twice. Their Theorem 17 credits Andrew Bremner with ruling out two-run cycles of length at most 30. The equivalence above removes the length restriction. Whether every positive orbit eventually returns to a pair remains open. [Conjecture 13](https://arxiv.org/pdf/1207.5099v2#page=14) · [Theorem 17](https://arxiv.org/pdf/1207.5099v2#page=16)

## From the orbit to a determinant

On a periodic orbit the gcd of adjacent entries is constant, since each subsequent gcd divides its predecessor. If every sum were composite, each new entry would be at most the average of its predecessors. An unequal pair would then strictly decrease its maximum within two steps, contradicting periodicity. At a prime sum the two positive summands are coprime. Thus the pairs of a nonconstant cycle are primitive. Rotating to an even entry splits a putative two-run cycle into two blocks. Each has two odd-sum steps followed by \(n\ge1\) averaging steps. [Coprimality](SubprimeTwoRunPrimeStep.lean) · [Rotation at the two even entries](SubprimeTwoRunRotation.lean)

Write \(D(w)(x,y)=(y,w(x+y))\). At an odd-sum step \(w=1\) or \(w=1/p\) for an odd prime \(p\). The average \(D(1/2)\) has eigenvalues \(1,-1/2\), so its \(n\)-th power depends affinely on \(t=(-1/2)^n\). The two-block matrix \(M\) fixes a nonzero vector. Hence \(\chi=1-\operatorname{tr}M+\det M=0\). This polynomial is affine separately in the two averaging parameters and the four node reciprocals. On the parameter domain it is nonincreasing in each reciprocal. Strict positivity or negativity on a box consequently takes four dyadic corner evaluations with the appropriate extreme reciprocals. [Return matrix](SubprimeTwoRunReturn.lean) · [Monotonicity](SubprimeTwoRunMonotone.lean) · [Four-corner criterion](SubprimeTwoRunFourCorners.lean)

## The finite certificate and its infinite tails

The averaging grid isolates exponents \(1,\ldots,9\) and contains every larger exponent in \([-1/2048,1/1024]\). The divisor grid isolates \(1\) and the reciprocals of odd primes up to 127. Its interval \([0,1/128]\) contains every larger reciprocal. These closed intervals cover arbitrarily long runs and arbitrarily large node divisors. At each subdivision Lean checks either strict determinant sign, an allowed cell, or both children of a valid split. All signs use integer arithmetic with positive denominators. [Grid](SubprimeTwoRunAtoms.lean) · [Certificate checker](SubprimeTwoRunCertificate.lean) · [Exhaustion](SubprimeTwoRunExhaustion.lean)

The remaining cases consist of 48 listed finite signatures and two symbolic patterns up to swapping the runs. For each listed signature an integer row of the return equation fixes the primitive positive pair. Iteration of the original least-prime-factor rule on that pair fails to return after the prescribed number of steps. In either symbolic pattern one block has a single averaging step and the unspecified node divisor satisfies \(p=15E+1\), \(E=2^n\). The other return equation forces an undivided prime term to equal \((9E+1)a\) with \(a\ge2\), or \((10E-1)x\) with \(x\ge2\). Both are composite. [Finite list](SubprimeTwoRunSignatures.lean) · [Primitive representatives](SubprimeTwoRunFinite.lean) · [Divisor equation](SubprimeTwoRunDivisor.lean) · [Prime obstruction](SubprimeTwoRunExceptional.lean)

The earlier notebook results concern basins of fixed points on dilated rays. The open external reduction bounds the potential along prefixes of injective orbits in an attempt to establish eventual periodicity. [Primitive rays](https://github.com/vincentkoc/solved-conjectures/pull/1002) · [Dilation density](https://github.com/vincentkoc/solved-conjectures/pull/1062) · [Prefix-potential reduction](https://github.com/lefttosolve2/open-math-agents/pull/130301)

## Kernel replay

An independent rebuild from the frozen sources replayed the canonical recurrence and 27 notebook modules through the kernel. All 30 object parts matched the development build byte for byte. The 34 embedded reports, inventory of 515 notebook declarations (including 44 private names), and six named reports in the original comparison used only `propext`, `Classical.choice` and `Quot.sound`. The comparison also elaborated the following examples on the pinned `step` and `EventuallyPeriodic`.

```lean
import SubprimeTwoRunOriginal

/-! Comparison against the pinned recurrence, its eventual-periodicity predicate, and the paper's two-even criterion. -/

set_option pp.fullNames true

open Arxiv.«1207.5099»

example (x y : ℕ) : step (x,y) =
    (y, if x+y < 2 then x+y else if (x+y).Prime then x+y else (x+y)/(x+y).minFac) := rfl

example (x y : ℕ) : EventuallyPeriodic (x,y) ↔
    ∃ a L : ℕ, 0 < L ∧ Function.IsPeriodicPt step L ((step^[a]) (x,y)) := Iff.rfl

example (x y L : ℕ) (hx : 0<x) (hy : 0<y) (hL : 0<L) (hr : (step^[L]) (x,y) = (x,y)) :
    ((Finset.range L).filter (fun k => Even (((step^[k]) (x,y)).2))).card = 2 ↔
      x=y ∧ Even y ∧ L=2 := TwoRun.original_two_even x y L hx hy hL hr

example (x y L : ℕ) (hx : 0<x) (hy : 0<y) (hL : 0<L) (hr : (step^[L]) (x,y) = (x,y))
    (hchange : ∃ k, (step^[k]) (x,y) ≠ (x,y)) :
    ((Finset.range L).filter (fun k => Even (((step^[k]) (x,y)).2))).card ≠ 2 := by
  apply TwoRun.no_two_run_cycle x y L hx hy hL hr
  intro hfixed
  obtain ⟨k,hk⟩ := hchange
  exact hk (hfixed.iterate k).eq

#print axioms Arxiv.«1207.5099».TwoRun.node_antitone
#print axioms Arxiv.«1207.5099».TwoRun.classified_root
#print axioms Arxiv.«1207.5099».TwoRun.rotate_even_pair
#print axioms Arxiv.«1207.5099».TwoRun.allowed_impossible
#print axioms Arxiv.«1207.5099».TwoRun.original_two_even
#print axioms Arxiv.«1207.5099».TwoRun.no_two_run_cycle
```
