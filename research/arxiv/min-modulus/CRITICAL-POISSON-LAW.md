# Poisson law for alternative multiset sums

Choose an $n$-element subset $A$ uniformly from $\mathbb Z/p_n\mathbb Z$, with $p_n$ prime. Let $X(A)$ count the size-$n$ multisets on $A$ whose sum is $\sum_{a\in A}a$, excluding the multiset which uses each element once. Put $B_n=\binom{2n-1}{n}$. If $B_n/p_n\to\lambda$ for a finite real $\lambda$, then for every fixed integer $t\ge0$,
\[
  \Pr(X(A)=t)\longrightarrow e^{-\lambda}\lambda^t/t!.
\]
In particular the proportion satisfying Fonollosa's original validity predicate tends to $e^{-\lambda}$. The denominator is $\binom{p_n}{n}$. The exact minimum over all moduli and all sets remains open. [Unordered point probabilities](MinModulusUnorderedPoissonLaw.lean) · [Original validity fraction](MinModulusValidCriticalWindow.lean)

## Counting the dependent profiles

Subtract the all-ones vector from each weak composition of $n$ into $n$ parts. Each of the $B_n-1$ nonzero vectors defines a linear equation on a tuple of independent uniform residues. An ordered list of equations of rank $r$ holds with probability $p_n^{-r}$. To recover the factorial moments it suffices to bound the number of distinct, rank-deficient lists on each rank scale. [Fiber count](MinModulusCriticalFibers.lean) · [Factorial moment bounds](MinModulusFactorialIncidences.lean)

Take $r$ basis rows and examine their columns. If the deviations include each $\pm e_j$, each $2e_j$, and the all-minus-one column, the only allowable nonzero row in their span is one of the original rows. The first patterns restrict each coefficient to zero or one, and the last prohibits two ones. Under independent geometric weights the probability of missing any prescribed pattern decays exponentially in $n$. Conditioning on each row sum costs only a polynomial factor for fixed $r$. Even an exceptional span has at most $(n+2)^r$ allowable rows, by projection to independent coordinates. These bounds make the deficient ranks negligible and give the limit $\lambda^k$ for every fixed labelled factorial moment of order $k$. [Span rigidity](MinModulusCriticalSpan.lean) · [Exceptional tables](MinModulusRareTables.lean) · [Moment limit](MinModulusCriticalMoments.lean)

Finite inclusion–exclusion bounds give each point probability for independent labels. Repeated labels have probability $1-(p_n)_n/p_n^n=o(1)$, and every unordered set has exactly $n!$ injective labellings. Reindexing verifies that the objects counted are actual multiplicity functions on $A$. [Finite inversion](MinModulusPoissonSieve.lean) · [Multiplicity functions](MinModulusActualMultiplicityCounts.lean)

## Source and scope

Fonollosa determines the minimum modulus for his super-increasing construction and conjectures its global optimality. The earlier notebook estimates for random valid sets cover the two sides of the critical scale. Ma and Tang study coverage of the whole group by subset sums, a different event. The canonical target, the active construction proofs and the Left to Solve record were checked for overlap. [Fonollosa](https://arxiv.org/abs/2607.08366) · [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2607.08366/MinModulus.lean) · [Solved finite cases and lower bound](https://github.com/google-deepmind/formal-conjectures/pull/8416) · [OMA proof record](https://github.com/lefttosolve2/open-math-agents/pull/17721) · [Left to Solve](https://lefttosolve.com/p/Arxiv.2607.08366.min_modulus) · [Earlier random estimates](https://github.com/vincentkoc/solved-conjectures/pull/1021) · [Ma and Tang](https://arxiv.org/abs/2602.05768)

Independent elaboration and kernel replay on Lean 4.33.1 covered the canonical problem, 15 earlier notebook modules and 18 new modules. The 103 embedded reports and the separate 84-declaration audit used at most `propext`, `Classical.choice` and `Quot.sound`.

```lean
import MinModulusUnorderedPoissonLaw

/-! Compare the unordered probability law with the original valid-set predicate. -/

set_option pp.fullNames true

open Arxiv.«2607.08366» Arxiv.«2607.08366».CriticalProfiles Arxiv.«2607.08366».RandomValidity
open Finset Filter
open scoped Topology

example : (type_of% @Arxiv.«2607.08366».min_modulus) =
    (∀ n N : ℕ, 2 ≤ n → 0 < N → N < minModulus n →
      ∀ A : Finset (ZMod N), A.card = n → ¬ IsValidMod A) := rfl

example {N : ℕ} (A : Finset (ZMod N)) : IsValidMod A =
    (∀ m : ZMod N → ℕ, ∑ a ∈ A, m a = A.card →
      ∑ a ∈ A, (m a : ZMod N)*a = ∑ a ∈ A,a → ∀ a ∈ A,m a=1) := rfl

open Classical in
example (n : ℕ) (p : Nat.Primes) :
    let _ : NeZero p.val := ⟨p.prop.ne_zero⟩
    primeFraction n p =
    (((univ : Finset (ZMod p.val)).powersetCard n).filter IsValidMod).card / (p.val.choose n : ℝ) := rfl

example {p : ℕ} (n : ℕ) (A : Finset (ZMod p)) :
    setProfileCount n A = (realizations n (fun a : A => (a.val : ZMod p))).card := rfl

example (p : ℕ → Nat.Primes) (rate : ℝ)
    (h : Tendsto (fun n => (((2*n-1).choose n : ℕ):ℝ)/(p n).val) atTop (𝓝 rate)) :
    Tendsto (fun n => primeFraction n (p n)) atTop (𝓝 (Real.exp (-rate))) :=
  original p h

example (p : ℕ → Nat.Primes) (rate : ℝ)
    (h : Tendsto (fun n => (((2*n-1).choose n : ℕ):ℝ)/(p n).val) atTop (𝓝 rate)) (t : ℕ) :
    Tendsto (fun n => setPointFraction t n (p n)) atTop
      (𝓝 ((rate^t/t.factorial)*Real.exp (-rate))) := unordered_point_limit p h t

#print axioms Arxiv.«2607.08366».CriticalProfiles.moment_limit
#print axioms Arxiv.«2607.08366».CriticalProfiles.original
#print axioms Arxiv.«2607.08366».CriticalProfiles.unordered_point_limit
```

From the pinned checkout with `runner` pointing to the notebook’s `scripts/replay-research`, run

```sh
lake env python3 "$runner" MinModulusUnorderedPoissonLaw
```
