# The least normalized sporadic count below maximal embedding dimension

Fix a multiplicity \(m\ge3\). Write \(c(S)\) for the conductor of a numerical semigroup, \(e(S)\) for its embedding dimension and \(n(S)=|S\cap[0,c(S))|\), including zero. Among semigroups of multiplicity \(m\) with \(e(S)<m\) and \(c(S)\ge C>0\), the infimum of \(mn(S)/c(S)\) tends to \(3/2\). At every positive cutoff it lies between \(3/2-3m/(2C)\) and \(3/2\).

The lower estimate follows from \(3c(S)\le 2mn(S)+3m\). This finite inequality holds whenever \(m\) is a positive member of \(S\) with \(e(S)<m\). For every \(h\ge2\), take all multiples of \(m\), all integers congruent to 1 modulo \(m\) starting at \(mh+1\), and every integer at least \(2mh\). The resulting semigroup has multiplicity \(m\), embedding dimension \(m-1\), conductor \(2mh\) and sporadic count \(3h\). Its normalized ratio equals \(3/2\), and its Wilf excess \(e(S)n(S)-c(S)\) is \((m-3)h\).

## Counts at fixed conductor

Fix \(c=mK+s+1\) with \(1\le s<m\) and \(K\ge 2t+3\). Among semigroups of multiplicity and embedding dimension both equal to \(m\), exactly \(\binom{m-3+t}{t}\) have conductor \(c\) and Wilf excess \(m-1-s+mt\). The count with that conductor and excess at most \(m-1-s+mt\) is \(\binom{t+m-2}{m-2}\).

To see the parameters, take \(t\) to be the number of nonmultiples of \(m\) below the conductor. The multiples contribute \(K+1\) more elements. Addition by \(m\) forces an occupied residue class to contain every later term in its class. Residue \(s\) contains the Frobenius gap at its top, so only \(m-2\) nonzero classes can contribute to \(t\). In the stated range the \(t\) entries are near enough to the conductor that every weak composition of \(t\) across those classes gives a semigroup. All its least positive residue representatives are irreducible, with \(m\) supplying the remaining generator. Conversely, the same construction recovers the semigroup from its counts. In particular, any semigroup in this sparse range containing \(m\) has embedding dimension \(m\). Its contrapositive gives the finite lower estimate above.

## Scope and sources

Wilf's original inequality uses \(e(S)n(S)\). The sharp asymptotic concerns \(mn(S)\) for \(e(S)<m\). The difference matters when \(e(S)\) is small. The DeepMind source also records the classical embedding-dimension-at-most-three case of Fröberg, Gottlieb and Häggkvist. The OMA reductions split by conductor and by embedding dimension, respectively. [Pinned conjecture and definitions](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/WilfNumericalSemigroupConjecture.lean) · [Conductor reduction](https://github.com/lefttosolve2/open-math-agents/blob/f911f82c1f98be7dde01b15cdd6e7c4e1b556293/reductions/WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R1.lean) · [Embedding-dimension reduction](https://github.com/lefttosolve2/open-math-agents/blob/f911f82c1f98be7dde01b15cdd6e7c4e1b556293/reductions/WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R2.lean)

Kaplan counts semigroups at fixed genus and multiplicity using residue coordinates. Eliahou and Marín-Aragón study Wilf's inequality for a bounded total number of left elements. Here the finite count fixes the conductor, multiplicity and excess, and the asymptotic lets the conductor grow at fixed multiplicity below maximal embedding dimension. The unrestricted conjecture remains open. [Kaplan](https://www.sciencedirect.com/science/article/pii/S0022404911002556) · [Eliahou and Marín-Aragón, *On numerical semigroups with at most 12 left elements*](https://arxiv.org/abs/2006.01480)

## Lean verification

The pinned canonical source and twelve notebook modules passed independent kernel replay on Lean 4.33.1. All 15 object parts matched the development build. The 24 embedded reports, the inventory of 128 named notebook declarations and the five comparison reports used only standard axioms.

```lean
import WilfSparseLimitingBoundary

/-! Wilf's original conductor, count, embedding dimension and explicit fixed-multiplicity statistics. -/

set_option pp.fullNames true

open scoped Classical
open AddSubmonoid Filter Topology WilfNumericalSemigroupConjecture
open WilfNumericalSemigroupConjecture.SparseDefect

example (S : AddSubmonoid ℕ) :
    sporadicCount S=((Finset.range (conductor S)).filter (fun x => x∈S)).card := by classical rfl

example {m : ℕ} {S : AddSubmonoid ℕ} (hS : IsNumericalSemigroup S) (hm : 0 < m) (hmem : m∈S)
    (he : embeddingDim S < m) : 3*conductor S ≤ 2*m*sporadicCount S+3*m :=
  nonmaximal_lower hS hm hmem he

example {m K s t : ℕ} (hs : s < m) (hpos : 0 < s) (hk : 2*t+3 ≤ K) :
    Nat.card {S : AddSubmonoid ℕ // IsNumericalSemigroup S ∧ m∈S ∧
      (∀ x,0 < x → x∈S → m ≤ x) ∧ conductor S=m*K+s+1 ∧ embeddingDim S=m ∧
      embeddingDim S*sporadicCount S=conductor S+(m-1-s+m*t)}=(m-2+t-1).choose t :=
  original_count hs hpos hk

example {m K s t : ℕ} (hs : s < m) (hpos : 0 < s) (hk : 2*t+3 ≤ K) :
    Nat.card {S : AddSubmonoid ℕ // IsNumericalSemigroup S ∧ m∈S ∧
      (∀ x,0 < x → x∈S → m ≤ x) ∧ conductor S=m*K+s+1 ∧ embeddingDim S=m ∧
      embeddingDim S*sporadicCount S ≤ conductor S+(m-1-s+m*t)}=(t+(m-2)).choose (m-2) :=
  original_cumulative hs hpos hk

example {m : ℕ} (hm : 3 ≤ m) : Tendsto (fun C : ℕ => sInf {r : ℝ | ∃ S : AddSubmonoid ℕ,
    IsNumericalSemigroup S ∧ m∈S ∧ (∀ x,0 < x → x∈S → m ≤ x) ∧ embeddingDim S < m ∧
    C ≤ conductor S ∧ 0 < conductor S ∧ r=(m:ℝ)*sporadicCount S/conductor S}) atTop (𝓝 (3/2:ℝ)) :=
  tail_limit hm

#print axioms WilfNumericalSemigroupConjecture.SparseDefect.original_count
#print axioms WilfNumericalSemigroupConjecture.SparseDefect.original_cumulative
#print axioms WilfNumericalSemigroupConjecture.SparseDefect.nonmaximal_lower
#print axioms WilfNumericalSemigroupConjecture.SparseDefect.Boundary.sharp_family
#print axioms WilfNumericalSemigroupConjecture.SparseDefect.tail_limit
```
