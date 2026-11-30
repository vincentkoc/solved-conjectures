# Shanks's conjecture at the jumps of the maximal prime gap

Write $p_n$ for the zero-indexed primes, $g_n=p_{n+1}-p_n$, and $G(x)=\max_{p_n<x}g_n$. A record index $r$ satisfies $g_n<g_r$ for all $n<r$. The following statements are equivalent.

1. $G(x)\sim (\log x)^2$ as real $x\to\infty$.
2. Along the record indices $r$, both $g_r/(\log p_r)^2\to1$ and $G(p_r)/g_r\to1$.

The first limit in item 2 is the second declaration in the pinned source. The second limit measures the jump. At a positive record index, $G(p_r)$ is the preceding record gap, since the running maximum includes only gaps starting strictly below its argument. Thus the extra condition is that successive record gaps have ratio tending to one. This equivalence supplies a criterion for the conjecture. The proof leaves the asymptotic size and relative jumps of the actual records open. [Pinned declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/MaximalPrimeGap.lean) · [Shanks, *On maximal gaps between successive primes*](https://doi.org/10.1090/S0025-5718-1964-0167472-8)

At a record prime $p_r$, the two evaluations $G(p_r)$ and $G(p_r+1)=g_r$ recover its left and right values. Since $\log(p_r+1)/\log p_r\to1$, item 1 gives both one-sided limits after normalization by $(\log p_r)^2$. Their quotient gives the jump condition.

For the converse, choose consecutive records $i,j$ with $p_i<x\le p_j$. The pinned strict cutoff gives $G(x)=g_i=G(p_j)$. On that entire plateau, $G(x)/(\log x)^2$ lies between $G(p_j)/(\log p_j)^2$ and $g_i/(\log p_i)^2$. Both bounding expressions tend to one. The proof uses unboundedness of the record indices and elementary estimates for the logarithm. Cohen’s Theorem 5 treats the related characterization using the largest of the first $n$ gaps. [Cohen, *Gaps Between Consecutive Primes and the Exponential Distribution*](https://doi.org/10.1080/10586458.2024.2362348)

## Comparison and replay

The notebook theorem `MaximalPrimeGap.RecordInterpolation.global_iff_records_and_jumps` takes infinitude of record indices as an explicit hypothesis. The bridge below uses jlgmaarav’s published factorial-gap proof to discharge it. Both conjectural propositions come directly from the pinned declarations through `type_of%`. [OMA proof 307](https://github.com/lefttosolve2/open-math-agents/pull/307) · [Exact source](https://github.com/lefttosolve2/open-math-agents/blob/025bde764752e9028cee1b4932138029f0022047/proofs/MaximalPrimeGap.infinite_maximalPrimeGapIndex.lean)

```lean
import ShanksRecordCriterion
import ShanksPublishedRecords

/-! The Shanks criterion with record infinitude supplied by OMA proof 307. -/
namespace MaximalPrimeGap.RecordInterpolation.Published

theorem original :
    (type_of% MaximalPrimeGap.shanks_maximal_prime_gap_conjecture) ↔
      (type_of% MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.variants.record_indices) ∧
      Filter.Tendsto (fun r : {n : ℕ // MaximalPrimeGap.IsMaximalPrimeGapIndex n} =>
        (sup_primeGap (Nat.nth Nat.Prime r.val : ℝ) : ℝ) / (primeGap r.val : ℝ))
        Filter.atTop (nhds 1) := by
  simpa only [left_value] using global_iff_records_and_jumps OMA.solution

#print axioms OMA.solution
#print axioms MaximalPrimeGap.RecordInterpolation.Published.original
end MaximalPrimeGap.RecordInterpolation.Published
```

Run the notebook dependencies from the notebook root with `FC` set to Formal Conjectures at `f606af160664c5a10952e9a957b100a1cd45bbeb`.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" ShanksRecordCriterion)
```

For the external bridge, compile the linked OMA source unchanged as `ShanksPublishedRecords.lean` and the fenced comparison as `ShanksOriginalComparison.lean` in the same environment. The OMA source has SHA-256 `849b95cb315d2f4b0573f7ccd4b2ac90ce59da48bc9250defeaaee21bb6975e9`. The independent Lean 4.33.1 build replayed seven named modules and checked 14 fully qualified axiom reports against the standard axioms.
