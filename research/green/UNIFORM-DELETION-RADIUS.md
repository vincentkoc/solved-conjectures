# The deletion radius of a critical binary sumset

Choose \(A\) uniformly from the \(s\)-element subsets of \(\mathbb F_2^n\), with \(n,s\to\infty\) and \(s^2/(2\cdot 2^n)\to\lambda>0\). The budget \(H\) is a sequence of nonnegative integers. For every fixed \(\varepsilon>0\), consider the event that **all** \(B\subseteq A\) obtained by deleting \(h=|A\setminus B|\le H\) labels satisfy
\[
  \left|\,|A+A|-|B+B|-hs e^{-\lambda}\,\right|\le\varepsilon hs.
\]
The probability tends to one for every \(\varepsilon>0\) **if and only if** \(H/s\to0\). If \(H\ge\theta s\) eventually for any fixed \(\theta>0\), there is a fixed \(\varepsilon>0\) for which the probability of a violating deletion tends to one. The labels may be chosen after inspecting the entire sample. [Exact radius](uniform-deletion-radius/Green51HereditaryEditRadius.lean) · [Proportional budgets](uniform-deletion-radius/Green51MacroscopicRemovalObstruction.lean)

## The finite estimate

Write \(N=2^n\), \(p_A=1-|A+A|/N\), and let \(s^2\le2KN\) with \(K\) an integer. If \(n>0\), \(10\le s\le N\), \(1296n^5\le s\), and \(ns\le N\), then for every \(\eta>0\), outside a fraction at most
\[
  \frac{2(2K)^{2K}+2}{N^2}+
  \frac{H^2 N\,32(K+30K^2+150K^3+240K^4+120K^5)}{\eta^4 s^4},
\]
every deletion of \(h\le H\) labels satisfies
\[
  \left|\,|A+A|-|B+B|-hs p_A\,\right|
     \le 3hs/n+h^2+\eta hs .
\]
The first term in the exceptional fraction comes from the uniform single-label influence estimate. For the second, put \(w_A(d)=|A\cap(A+d)|\) and \(M(A)=\sum_{d\ne0}w_A(d)^5\). For every \(U\subseteq A\), two Cauchy–Schwarz inequalities give
\[
   \left(\sum_{x\ne z\in U}w_A(x+z)\right)^4\le |U|^6 M(A).
\]
The sum counts ordered pairs. Since \(U\) lies in \(A\), its number of ordered representations of \(d\) is bounded by \(w_A(d)\). Applying this inequality to the removed labels controls every choice by one statistic of \(A\). Its expectation follows from the first five factorial moments of a matching count. [Fifth moment](uniform-deletion-radius/Green51FifthMatchingMoment.lean) · [Subsample inequality](uniform-deletion-radius/Green51SubsamplePairEnergy.lean) · [Observed-density estimate](uniform-deletion-radius/Green51HereditaryRemovalWindow.lean) · [Single-label and mixed-edit estimates](ADAPTIVE-SUMSET-EDITS.md)

## Why a proportional budget fails

Retain \(\lfloor(1-\rho)s\rfloor\) labels, for a fixed \(0<\rho<1\). Counting incidences between the two uniform slices shows that a typical \(A\) contains a typical subsample of that size. Their sumset densities tend to \(1-e^{-\lambda}\) and \(1-e^{-\lambda(1-\rho)^2}\), respectively. The linear loss formula would require
\[
   e^{-\lambda(1-\rho)^2}=e^{-\lambda}(1+2\lambda\rho).
\]
For any \(u>0\) with \(3u<\min(\theta,1)\), this identity fails for at least one of \(\rho=u,2u,3u\). The logarithm of the left side is quadratic, so its third finite difference vanishes. On the right the same relation would force \((1+x)^3(1+3x)=(1+2x)^3\) with \(x=2\lambda u>0\). The difference is \(2x^3+3x^4\). [Nested-slice count](uniform-deletion-radius/Green51NestedDeletionSlices.lean) · [Three retention fractions](uniform-deletion-radius/Green51ExponentialSecantMismatch.lean) · [Uniform-slice sumset density](UNIFORM-POISSON-HISTOGRAM.md)

An independent enumeration checked the interaction inequality and deterministic deletion error for 30,268 nested pairs on the square-root slices in dimensions one through four. It also checked the double-counting bound for 64 families of subsamples. The asymptotic theorem concerns the uniform random model. The original Green 51 extremal problem remains open.

Independent qualification checked 483 notebook source hashes and 486 kernel objects. There were 469 prior dependency-closed receipts and 17 fresh checks, including both pinned host modules and the literal comparison. The 14 new modules matched independently compiled objects byte for byte. All 49 new declarations and 1780 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51MacroscopicRemovalObstruction
~~~
