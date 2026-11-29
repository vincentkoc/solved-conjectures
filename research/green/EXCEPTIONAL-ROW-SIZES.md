# Row sizes that preclude a second root orbit

Call a positive integer \(k\) exceptional if there is no \(k\)-point row \(B\) in any binary cube such that \(B+B\) misses just one nonzero sum and the modified square of \(B\) has a second translation orbit of roots. Then
\[
  \#\{k\le X:k\ \text{exceptional}\}
       \sim \frac{773}{315}\frac{X}{\log X}.
\]
The seven families \(sp\), with \(p\) prime and \(s\in\{1,2,3,5,6,7,9\}\), consist entirely of exceptions. Outside these families the number of exceptions has order \(X/(\log X)^2\). These are counts of integer sizes across all ambient dimensions. [Single-orbit equivalence](exceptional-row-sizes/Green51RootSizeCensus.lean) · [Counting theorem](exceptional-row-sizes/Green51ExceptionalPrimeScale.lean) · [Secondary order](exceptional-row-sizes/Green51SharpSecondaryScale.lean) · [Root-orbit criterion](dense-root-count/Green51DistinctRootOrbits.lean)

For a nonmaximum root the two fibre sizes multiply to \(k\), and each lies in \(\{4,8\}\cup[10,\infty)\). Conversely an allowed divisor \(c\mid k\) produces a witness whenever \(k\ge40c^2\). If \(k\) is exceptional and exceeds \(40\cdot81^2\), its least allowed divisor must therefore be prime. Factoring again shows that \(k\) belongs to a main family or has the form \(spq\) with \(s\) one of the seven multipliers and \(p\le q\le\sqrt{40k}\) both prime. [Least divisor](exceptional-row-sizes/Green51LeastAdmissibleDivisor.lean) · [Factor classification](exceptional-row-sizes/Green51LargeExceptionalFactors.lean) · [Linear fibre construction](RECIPROCAL-DERIVATIVES.md)

Writing \(E(X)\) for the exceptional count, the finite estimate is
\[
  \sum_s\pi(\lfloor X/s\rfloor)-63\le E(X)\le
  \sum_s\pi(\lfloor X/s\rfloor)+40\cdot81^2+
       7\pi(\lfloor\sqrt{40X}\rfloor)^2 .
\]
The columns of main primes exceeding 9 are disjoint. The prime number theorem at the seven fixed dilations gives the leading coefficient \(\sum_s1/s=773/315\). For the lower secondary bound, put \(Y=\lfloor\sqrt X\rfloor\) and choose primes \(Y/3<p\le Y/2<q\le Y\). Their product is exceptional because every realisable ordered pair of fibre sizes \(c\le d\) must satisfy \(d>(2+\sqrt3)c\). Here \(p,q\) are the only possible nontrivial factors and \(q<3p\). These products are distinct and eventually outside all seven columns. [Finite prime counts](exceptional-row-sizes/Green51ExceptionalSizeCounts.lean) · [Secondary lower bound](exceptional-row-sizes/Green51ExceptionalSemiprimeCounts.lean)

## Ordinary prime number theorem and replay

The notebook takes the ordinary prime number theorem as its only analytic input. The following specialization discharges it using the theta notebook's fixed-progression result and the pinned Wiener theorem. Its three declarations are unconditional. The underlying theorem is from the PrimeNumberTheoremAnd project at commit `55270df807213fc3584523d09e0311d7dc073ff5`. [Verified theta bridge](../arxiv/theta-sum/NATURAL-PRIME-MEAN.md) · [Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean)

```lean
import Green51RootSizeCensus
import ThetaPNTCorollaries

/-! Exceptional one-hole root cardinalities on the ordinary prime number scale. -/

namespace Green51RootSizeSieve

open Filter Topology Real
open Arxiv.«2501.03234».ThetaPNTCorollaries Arxiv.«2501.03234».ThetaNaturalPrimeMeans
open Arxiv.«2501.03234».ThetaPrimeDensity

theorem ordinary_prime_count : PrimeCountLaw := by
  simpa [PrimeCountLaw,primeSet,Nat.mod_one,Nat.primesLE_card_eq_primeCounting] using
    prime_count_of_mangoldt (progression_mangoldt (q:=1) (a:=0) (by decide) (by decide) (by decide))

theorem ordinary_exceptional_sizes :
    Tendsto (fun X : ℕ => ((exceptionSet X).card:ℝ)*log X/X) atTop (𝓝 (773/315:ℝ)) :=
  exceptional_limit ordinary_prime_count

theorem ordinary_secondary_scale :
    ∀ᶠ X : ℕ in atTop, (1/24:ℝ) ≤ ((residualExceptions X).card:ℝ)*(log X)^2/X ∧
      ((residualExceptions X).card:ℝ)*(log X)^2/X≤18000 :=
  secondary_order ordinary_prime_count

#print axioms ordinary_secondary_scale
#print axioms ordinary_prime_count
#print axioms ordinary_exceptional_sizes

end Green51RootSizeSieve
```

For the joint replay, set `NOTEBOOK` to a writable notebook checkout and `PNT_CHECKOUT` to the built, pinned PNT checkout. Run the block from the pinned Formal Conjectures directory. It materializes the two documented bridge modules in a fresh directory for the standard notebook runner.

```sh
set -eu
bridge_dir=$(mktemp -d "$NOTEBOOK/research/green-bridge.XXXXXX")
trap 'rm -f "$bridge_dir/ThetaPNTCorollaries.lean" "$bridge_dir/Green51OrdinaryRootSizes.lean"; rmdir "$bridge_dir"' EXIT
extract_lean() {
  awk '/^```lean$/ { active = 1; next } active && /^```$/ { exit } active { print }' "$1"
}
extract_lean "$NOTEBOOK/research/arxiv/theta-sum/NATURAL-PRIME-MEAN.md" > "$bridge_dir/ThetaPNTCorollaries.lean"
extract_lean "$NOTEBOOK/research/green/EXCEPTIONAL-ROW-SIZES.md" > "$bridge_dir/Green51OrdinaryRootSizes.lean"
pnt_path=$(cd "$PNT_CHECKOUT" && lake env printenv LEAN_PATH)
pnt_src=$(cd "$PNT_CHECKOUT" && lake env printenv LEAN_SRC_PATH)
lake env sh -ec '
  export LEAN_PATH="$LEAN_PATH:$1" LEAN_SRC_PATH="$LEAN_SRC_PATH:$2"
  python3 "$3/scripts/replay-research" Green51OrdinaryRootSizes
' sh "$pnt_path" "$pnt_src" "$NOTEBOOK"
```
