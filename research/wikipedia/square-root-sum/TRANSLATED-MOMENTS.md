# Comparing square-root sums by the first unequal moment

Let $a,b$ be finite lists of offsets in $[0,H]$. Write $N=|a|+|b|$, let $D$ count their distinct offsets, and set $M_j(a)=\sum_{h\in a}h^j$, so $M_0(a)=|a|$. The input lists of radicands are $T+a$ and $T+b$, where $T$ is a positive integer. If $r$ is the first index with $M_r(a)\ne M_r(b)$ and $2NH^{r+1}\le T$, then the sign of
$$
 \Delta=\sum_{h\in a}\sqrt{T+h}-\sum_{h\in b}\sqrt{T+h}
$$
is the sign of $\binom{1/2}{r}(M_r(a)-M_r(b))$, and
$$
 |\Delta|\ \ge\ \frac{\sqrt T}{2T^r}\left|\binom{1/2}{r}\right|.
$$
Thus the original Boolean uses the increasing moment comparison for $r=0$ and for odd $r$, and the reversed comparison for positive even $r$. Agreement of the first $D$ moments, starting at zero, forces equal offset multiplicities.

**One machine on the original lists.** Suppose the two lists can be permuted to a common list followed by these translated offsets, with $H\ge1$ and $2NH^D\le T$. A single polynomial-time Turing machine decides the exact two-sided comparison for every such pair. Only the two original lists are supplied to the machine. It also handles equality. The unrestricted polynomial-time comparison problem remains open. [Pinned Boolean and Turing-machine predicate](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/SquareRootSum.lean)

**Inputs of unbounded square-class rank.** For every fixed $k$ and every sufficiently large $n$, there exists a positive $T$ such that every bipartition of $T,\ldots,T+n-1$ satisfies the cluster promise, has pair encoding length $L\le40(n+2)^3$, and lies outside the earlier promise $2^r\le(L+1)^k$ for a generating sublist of length $r$. Each radicand has a distinct prime label of odd valuation absent from the others. Every spanning sublist must include them all. [Earlier logarithmic square-class theorem](https://github.com/vincentkoc/solved-conjectures/pull/1003)

## Argument and prior results

Expand $\sqrt{1+z}$ through degree $r$ at zero. For $z\ge0$ the absolute remainder is bounded by $|\binom{1/2}{r+1}|z^{r+1}$. Subtracting the two list expansions removes every lower moment. The first unequal moment is an integer of absolute value at least one, and $2NH^{r+1}\le T$ bounds the error by half the absolute contribution from one unit of that moment. Polynomial interpolation on the distinct offsets detects equal multisets. The encoded input length then controls the precision needed by the fixed integer-square-root test.

Kayal and Saha already prove polynomial-time comparison for a class of polynomial integers evaluated at sufficiently large bases in Theorem 1.4. Qian and Wang construct nearly cancelling sums of roots of special integers. Besevic's Proposition 1.1 gives the Vandermonde obstruction for fixed linear radicands. The finite threshold here depends explicitly on the first unequal moment, or on the number of distinct offsets. The theorem includes an exact sign rule, explicit separation, a machine in the pinned model and a family outside the earlier logarithmic-rank promise. Cheng gives the multiplicative-generator separation underlying that earlier regime. [Kayal–Saha](https://www.csa.iisc.ac.in/~chandan/research/Sum_sqrroot.pdf) · [Qian–Wang](https://www.aporc.org/LNOR/6/ISORA2006F15.pdf) · [Besevic, Proposition 1.1](https://hexagonmath.org/pdf/2611.01119v2) · [Cheng](https://arxiv.org/abs/cs/0603002)

## Pinned replay

Desenyon's OMA reduction isolates the integer-square-root tests as H4. Nijv proves their polynomial-time implementation. The notebook proves that the second test at parameter one gives the original Boolean under the cluster promise. The H3 submissions concern composition of comparator inputs and Boolean outputs. [Reduction](https://github.com/lefttosolve2/open-math-agents/pull/292) · [H4 proof](https://github.com/lefttosolve2/open-math-agents/pull/6723) · [H3 submission](https://github.com/lefttosolve2/open-math-agents/pull/159648)

Run the notebook modules from the pinned Lake environment with the notebook's replay runner.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" SquareRootShiftMomentTest SquareRootShiftRankSeparation)
```

For the machine theorem, compile the unchanged parent reduction as `OMAReductions.R_PolyTime_isPolyTime_squareRootSumTwoSided_R1`. Name the H4 source `SquareRootShiftH4.lean` and prepend the single line `import SquareRootEncodingWidths` to the original bytes. This orders initialization of generated encoding equations across the joined imports. The parent SHA-256 is `cb02672bf8797144ec99cf32dd0d6dcd3f3a5a6c8f18749fffdd175809c5d5bd`. The original and prefixed H4 digests are `6ff710bfefe55ea6ddffb34bbc4e71457c6ee8c2e50ca18d53e0e247ab702fa5` and `6dc5bf064f517442086dce43232b20e5a4e27a91a3a5679a03294f8cbe46fe6b`. [Immutable reduction](https://github.com/nijv/open-math-agents/blob/4b74303bcbffb6ebe6c0b44f1e0f1d1c2de69be3/reductions/PolyTime.isPolyTime_squareRootSumTwoSided.R1.lean) · [Immutable H4](https://github.com/nijv/open-math-agents/blob/4b74303bcbffb6ebe6c0b44f1e0f1d1c2de69be3/proofs/PolyTime.isPolyTime_squareRootSumTwoSided.R1.H4.lean)

Compile the following module as `SquareRootShiftPublishedMachine` against that closure.

```lean
import SquareRootShiftComparison
import SquareRootShiftH4

/-! Uniform polynomial-time comparison on the translated cluster promise, using the
previously checked Turing-machine implementation of the fixed-precision test. -/

set_option pp.fullNames true

namespace PolyTime.RadicalShift.PublishedMachine

open ComplexityTheory RadicalSeparation

theorem original_cluster_machine :
    ∃ f : List ℕ × List ℕ → Bool, IsPolyTime f ∧ ∀ A B : List ℕ,
      Cluster A B → f (A,B) = PolyTime.squareRootSumTwoSided A B :=
  ⟨machineTest 0, (OMA.solution 1).2, fun _ _ h => machine_correct h⟩

#print axioms PolyTime.RadicalShift.PublishedMachine.original_cluster_machine

end PolyTime.RadicalShift.PublishedMachine
```

The independent Lean 4.33.1 build at the pinned source kernel-replayed 23 modules and matched 25 compiled object parts. The ownership-checked inventory covers 701 names, including 547 private names. The 58 embedded reports and the six direct reports use subsets of `propext`, `Classical.choice` and `Quot.sound`. The matching named-audit digest is `399a22628aa8dc2064ea9083bc1942a381597be3231478df4630325271316856`.

## Direct comparison

```lean
import SquareRootShiftMomentTest
import SquareRootShiftRankSeparation
import SquareRootShiftPublishedMachine

/-! Direct comparison with the pinned Boolean, both unaltered input lists, the Turing-machine
predicate, and the earlier logarithmic square-class-rank promise. -/

set_option pp.fullNames true

namespace PolyTime.RadicalShift

open Real ComplexityTheory RadicalSeparation Filter

#check (@PolyTime.isPolyTime_squareRootSumTwoSided : IsPolyTime (Function.uncurry PolyTime.squareRootSumTwoSided))

example (A B : List ℕ) : PolyTime.squareRootSumTwoSided A B =
    decide ((A.map (fun n => √(n:ℝ))).sum ≤ (B.map (fun n => √(n:ℝ))).sum) := rfl

example (T r H : ℕ) (a b : List ℕ) (hT : 0<T) (hwidth : ∀ m∈a++b,m≤H)
    (h : ∀ j<r,moment a j=moment b j) (hd : moment a r≠moment b r)
    (ht : 2*(a.length+b.length)*H^(r+1)≤T) :
    PolyTime.squareRootSumTwoSided (a.map (T+·)) (b.map (T+·)) =
      decide (if r=0 ∨ Odd r then moment a r ≤ moment b r else moment b r ≤ moment a r) :=
  moment_test hT hwidth h hd ht

example : ∃ f : List ℕ × List ℕ → Bool, IsPolyTime f ∧ ∀ A B : List ℕ,
    (∃ (a b c : List ℕ) (T H : ℕ), 0<T ∧ 1≤H ∧ A.Perm (c++a.map (T+·)) ∧
      B.Perm (c++b.map (T+·)) ∧ (∀ m∈a++b,m≤H) ∧
      2*(a.length+b.length)*H^((a++b).toFinset.card) ≤ T) →
      f (A,B) = PolyTime.squareRootSumTwoSided A B :=
  PublishedMachine.original_cluster_machine

example (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∃ T : ℕ, ∀ a b : List ℕ, (a++b).Perm (List.range n) →
    Cluster (a.map (T+·)) (b.map (T+·)) ∧ inputBits (a.map (T+·)) (b.map (T+·)) ≤ 40*(n+2)^3 ∧
    ¬rankPromise k (a.map (T+·)) (b.map (T+·)) := full_rank_clusters k

#print axioms PolyTime.RadicalShift.translated_sign_gap
#print axioms PolyTime.RadicalShift.moment_test
#print axioms PolyTime.RadicalShift.machine_at_first
#print axioms PolyTime.RadicalShift.machine_correct
#print axioms PolyTime.RadicalShift.full_rank_clusters
#print axioms PolyTime.RadicalShift.PublishedMachine.original_cluster_machine

end PolyTime.RadicalShift
```
