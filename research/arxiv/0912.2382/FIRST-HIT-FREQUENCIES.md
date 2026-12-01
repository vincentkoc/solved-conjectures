# Limits for first-hit frequencies of the curling number

For a finite integer alphabet $A$ of size $q\ge2$, choose a length-$n$ word uniformly from $A^n$. At each step append the curling number of the current word. Let $t_A(n,i)$ count the seeds whose first output equal to one occurs at step $i$, numbering the first output zero. For every fixed $i\ge0$ there is a limiting frequency $a_{A,i}$, and the proof gives the finite error
\[
 \left|\frac{t_A(n,i)}{q^n}-a_{A,i}\right|\le\frac{10}{2^j}
 \qquad\text{whenever }i+3+2j\le n.
\]
For $A=\{2,3\}$ this is the tail-length table $t(n,i)$ of Chaffin, Linderman, Sloane and Wilks. Section 4 of their paper studies these counts computationally and estimates the mean. Whether every nonempty seed eventually produces one remains open. The bound controls each fixed first-hit frequency and leaves both its total mass over $i$ and the limiting mean undetermined. [First-hit theorem](CurlingFirstHitFrequencies.lean) · [Chaffin, Linderman, Sloane and Wilks, §4](https://cs.uwaterloo.ca/journals/JIS/VOL16/Sloane/sloane3.pdf#page=23)

## Uniformity over finite histories

For any property $P$ of the first $T$ outputs, its probability has a limit as $n\to\infty$. The error is at most $10/2^j$ for $n\ge T+2+2j$, uniformly in $P$. Thus the probabilities at seed lengths $n,m\ge T+2+2j$ differ by at most $20/2^j$ for every such event. The output history uses the original functions $k$ and $S$; newly appended symbols can lie outside $A$. [Finite events](CurlingFiniteTraceEvents.lean) · [Geometric estimate](CurlingGeometricApproximation.lean)

Couple a seed to the word formed by prepending one independent uniform symbol. At the first differing output the longer word must be a whole power. A repeated suffix omitting the prepended symbol would have been available to the shorter word. Before that first difference the two words have accumulated the same outputs. Consequently the longer seed, of length $N$, is recoverable from a repeated prefix block of length at most $\lfloor(N+T)/2\rfloor$. The number of vulnerable seeds is at most $\sum_{d=0}^{\lfloor(N+T)/2\rfloor}q^d$ when $2\le N$ and $T\le N$. Summing the resulting one-step error gives the uniform limit. [First disagreement](CurlingPrefixDisagreement.lean) · [Reconstruction](CurlingPrefixCompression.lean) · [Seed count](CurlingPrefixWordCounts.lean)

## Comparison and replay

The earlier notebook result bounds how long an individual word can avoid one while using only short witnesses. The DeepMind file records the pointwise conjecture and basic invariants. The OMA reduction splits on the arrival of a fresh symbol, with a proof for that case. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/0912.2382/CurlingNumberConjecture.lean) · [Finite-witness bound](https://github.com/vincentkoc/solved-conjectures/pull/1011) · [DeepMind invariants](https://github.com/google-deepmind/formal-conjectures/pull/7049) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/29044) · [Fresh-symbol case](https://github.com/lefttosolve2/open-math-agents/pull/33132)

Independent elaboration and kernel replay on Lean 4.33.1 covered the pinned problem, the earlier bounded-window module and six new modules. All 21 embedded reports and the 28 separately audited declarations used at most `propext`, `Classical.choice` and `Quot.sound`.

```lean
import CurlingFirstHitFrequencies

/-! Compare the original trajectory and the first occurrence of one on finite words. -/

set_option pp.fullNames true

open Arxiv.«0912.2382» Arxiv.«0912.2382».PrefixLaws Finset Filter
open scoped Topology

example : (type_of% @Arxiv.«0912.2382».curling_number_conjecture) =
    (∀ L : List ℤ, L ≠ [] → ∃ m, k (S L m)=1) := rfl

open Classical in
example (A : Finset ℤ) (n t : ℕ) : firstHitWords A n t =
    (words A n).filter (fun L => k (S L t)=1 ∧ ∀ i<t, k (S L i)≠1) := rfl

example (t : ℕ) : ∃ a : ℝ,
    Tendsto (fun n => ((firstHitWords ({2,3} : Finset ℤ) n t).card:ℝ)/(2:ℝ)^n) atTop (𝓝 a) ∧
    ∀ n j : ℕ, t+3+2*j ≤ n →
      |((firstHitWords ({2,3} : Finset ℤ) n t).card:ℝ)/(2:ℝ)^n-a| ≤ 10/(2:ℝ)^j := by
  simpa using original (A:=({2,3} : Finset ℤ)) (by decide) t

#print axioms Arxiv.«0912.2382».PrefixLaws.uniform_history
#print axioms Arxiv.«0912.2382».PrefixLaws.two_sizes
#print axioms Arxiv.«0912.2382».PrefixLaws.original
```

From the pinned checkout with `runner` pointing to the notebook’s `scripts/replay-research`, run

```sh
lake env python3 "$runner" CurlingFirstHitFrequencies
```
