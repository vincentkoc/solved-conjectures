# Many decimal Smith multiples below a common cutoff

Let $0<c<\log 2$. For every sufficiently large integer $X$, put $L=\log\log X$ and $T=\exp(\exp(cL/\log L))$. Every integer $1\le d\le T$ divides at least $T$ distinct decimal Smith numbers at most $X$. These are composite integers whose digit sum equals the total digit sum of their prime factors counted with multiplicity. The same cutoff and threshold work for all the divisors $d$ at once. [Original predicate and unconditional theorem](SmithMcDanielEstimateTransfer.lean.in) · [Pinned DeepMind declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/SmithNumber.lean)

## Finite count and size of the construction

Write $\Omega(m)$ for the number of prime factors with multiplicity. If $n,d>0$, $d\le2^K$ and $18K+106\le\Omega(10^n-1)$, the construction gives at least $2^K$ Smith multiples of $d$ through $10^{4n}$. Choose $u=d(10j+1)$ for $0\le j<2^K$. McDaniel's digit estimates supply exponents $i,b$ for which $(10^n-1)u\,2^i 10^b$ is Smith. After cancellation of the common factors, removing all powers of two and five recovers $10j+1$, so the outputs are distinct. [Multiplier estimates](SmithPrescribedMultiplier.lean) · [Finite count](SmithCommonCutoffCounts.lean) · [McDaniel's construction](https://www.mathstat.dal.ca/FQ/Scanned/25-1/mcdaniel.pdf)

For every divisor $e$ of $n$, the cyclotomic factor $\Phi_e(10)$ is greater than one. Hence $\Omega(10^n-1)\ge\tau(n)$. A squarefree product of $r$ primes gives $\tau(n)=2^r$. Taking $c/\log 2<b<1$, choose $r=\lfloor bL/\log L\rfloor$ distinct primes up to $16L$ using Chebyshev's prime-counting bound. Their product has $10^{4n}\le X$ eventually. The slack in $c<b\log 2$ makes $2^r$ sufficient for the required $K$. [Cyclotomic factors](SmithRepunitCyclotomicFactors.lean) · [Prime supply](SmithSmallPrimeProducts.lean) · [Choice of exponents](SmithUniformSeedBudget.lean) · [Common cutoff](SmithUniformMultipleCounts.lean)

## Source and comparison

McDaniel proved infinitude of decimal Smith numbers. Jakeybakeypants' OMA proof supplies three digit identities and estimates used by the final adapter. The six self-contained modules take exactly those statements as input; the comparison module discharges them from the immutable source. Costello and Lewis give an explicit infinite family and Witno constructs Smith multiples for classes of primes with small digit sums. The count above is uniform for every divisor through the growing threshold. The separate infinitude question for consecutive Smith numbers remains open. [OMA proof](https://github.com/lefttosolve2/open-math-agents/blob/3b169cf625715a4f382f2e4b8067f25b3b2afcea/proofs/SmithNumber.mcdaniel_infinitely_many_smith_numbers.lean) · [Proof record](https://github.com/lefttosolve2/open-math-agents/pull/16996) · [Costello and Lewis](https://web.cs.ucla.edu/~klinger/nmath/lotsofsmiths.pdf) · [Witno](https://thaijmath.com/index.php/thaijmath/article/view/612)

Independent elaboration and kernel replay on Lean 4.33.1 checked nine modules, including the original problem and the unmodified external proof. All 20 embedded and 35 separately audited declarations used at most `propext`, `Classical.choice` and `Quot.sound`.

```lean
import SmithMcDanielEstimateTransfer

/-! Check the original Smith predicate, common cutoff and prescribed-divisor quantifiers. -/

set_option pp.fullNames true

open SmithNumber SmithNumber.MultipleCounts Filter Real

example : (type_of% @SmithNumber.mcdaniel_infinitely_many_smith_numbers) =
    ({n : ℕ | IsSmithNumber 10 n}.Infinite) := rfl

example : (type_of% @SmithNumber.infinite_smith_brothers) =
    ({n : ℕ | IsSmithNumber 10 n ∧ IsSmithNumber 10 (n+1)}.Infinite) := rfl

example (m : ℕ) : IsSmithNumber 10 m =
    (2 ≤ 10 ∧ m.Composite ∧ digitSum 10 m = (m.primeFactorsList.map (digitSum 10)).sum) := rfl

example (d X : ℕ) : smithMultiples d X =
    ((Finset.Icc 1 X).filter (fun m => d ∣ m ∧ IsSmithNumber 10 m)) := rfl

example {c : ℝ} (hc : 0 < c) (hc2 : c < log 2) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 0 < d →
      (d:ℝ) ≤ exp (exp (c * (log (log X) / log (log (log X))))) →
      exp (exp (c * (log (log X) / log (log (log X))))) ≤
        (((Finset.Icc 1 X).filter (fun m => d ∣ m ∧ IsSmithNumber 10 m)).card : ℝ) :=
  original hc hc2

#print axioms SmithNumber.MultipleCounts.mcdaniel_input
#print axioms SmithNumber.MultipleCounts.original
#print axioms SmithNumber.MultipleCounts.finite_original
```

For the unconditional comparison, use a checkout of the pinned DeepMind revision at `$FC` and the OMA commit above in `$OMA`. Run from the notebook root.

```sh
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
external="$snapshot/external"
mkdir -p "$external"
git -C "$OMA" show 3b169cf625715a4f382f2e4b8067f25b3b2afcea:proofs/SmithNumber.mcdaniel_infinitely_many_smith_numbers.lean > "$external/SmithMcDanielDigitInput.lean"
bridge="$snapshot/research/wikipedia/smith-numbers/SmithMcDanielEstimateTransfer.lean"
cp "$bridge.in" "$bridge"
(cd "$FC" && lake build FormalConjectures.Wikipedia.SmithNumber && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$1:$LEAN_SRC_PATH"
  (cd "$1" && lean -R . -o SmithMcDanielDigitInput.olean SmithMcDanielDigitInput.lean)
  python3 "$2/scripts/replay-research" SmithMcDanielEstimateTransfer
' sh "$external" "$snapshot")
```
