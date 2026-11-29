# Missing root sizes at squarefree semiprimes

Let \(p<q\) be primes and \(k=pq\). A successful size has a \(k\)-point row \(B\) in a binary cube of order at most \(8k\). The sumset \(B+B\) misses just one nonzero direction, and the roots of the modified square have both possible sizes, \(k+1\) and \(p+q\), with all ordered factor pairs realized. For the number \(F(X)\) of squarefree semiprimes \(k\le X\) failing this condition,
\[
  F(X)\sim \frac{247}{210}\frac{X}{\log X}.
\]
The four small primes \(2,3,5,7\) supply the coefficient \(\tfrac12+\tfrac13+\tfrac15+\tfrac17\). Each forces a forbidden fibre size. Their columns with second prime exceeding nine are disjoint. Removing them leaves \(\Theta(X/\log^2 X)\) failures. [Squarefree root condition](complete-divisor-spectra/Green51SeparatedPrimeStrata.lean) · [Small factors](semiprime-root-spectra/Green51SmallSemiprimeColumns.lean) · [Ordinary count](semiprime-root-spectra/Green51SemiprimeColumnLimit.lean)

When \(p>7\) and \(q\ge128p\), the simultaneous construction succeeds. Otherwise a failure outside the four columns, apart from the small products through 81, has both primes at most \(\sqrt{128X}\). For the matching lower order, take \(\lfloor\sqrt X\rfloor/3<p\le\lfloor\sqrt X\rfloor/2<q\le\lfloor\sqrt X\rfloor\). The fibre separation inequality rules out a second root size because \(q\le3p\). [Factor bounds](semiprime-root-spectra/Green51SemiprimeRemainder.lean) · [Comparable primes](semiprime-root-spectra/Green51SeparatedSemiprimeFailures.lean) · [Secondary order](semiprime-root-spectra/Green51SemiprimeErrorScale.lean)

## Reciprocal prime sampling

Draw \(p,q\le X\) independently, with replacement, giving prime \(p\) weight \(1/(pH_X)\), where \(H_X=\sum_{p\le X}1/p\). Equal draws fail the squarefree requirement. If \(f(X)\) is the failure probability and \(S=247/210\), then
\[
 H_X^2 f(X) - 2S H_X \longrightarrow K,\qquad
 H_X f(X)\longrightarrow 247/105 .
\]
In fact \(K+S^2\) is the total reciprocal mass of all ordered failing pairs with both primes above seven. The truncated mass increases to a finite limit. In a dyadic step, the contribution from pairs with larger prime between \(Y\) and \(2Y\) is at most \(128\pi(2Y)^2/Y^2\). The prime number theorem makes these increments summable. This leaves the exact finite contribution \(2SH_X-S^2\) from drawing a small prime in either position. [Dyadic bound](semiprime-root-spectra/Green51ReciprocalSemiprimeTail.lean) · [Finite identity](semiprime-root-spectra/Green51ReciprocalPairDecomposition.lean) · [Limiting correction](semiprime-root-spectra/Green51SemiprimeSamplingLaws.lean)

The arithmetic check through \(10^6\) found 209,867 squarefree semiprimes. Of these, 101,429 have a small factor, 12,916 further pairs satisfy the comparable-prime obstruction, and 49,774 satisfy the sufficient construction ratio. The two inequalities leave 45,748 cases undecided. The ordinary count and reciprocal sampling law concern different populations.

## Unconditional specialization

The following module supplies the ordinary prime number theorem through the pinned Wiener proof. [Wiener input and replay instructions](EXCEPTIONAL-ROW-SIZES.md)

```lean
import Green51SemiprimeSamplingLaws
import Green51OrdinaryRootSizes

/-! Semiprime sampling laws with the pinned ordinary prime number theorem. -/

namespace Green51SemiprimeReadouts

open Filter Real Topology Green51RootSizeSieve Green51PrimeTupleSpectra Green51OrdinaryPrimeSpectra

theorem ordinary_semiprime_rates :
    Tendsto (fun X : ℕ => ((failed 2 X).card:ℝ)*log X/X) atTop (𝓝 (247/210:ℝ)) ∧
    Tendsto (fun X : ℕ => mass X*failure 2 X) atTop (𝓝 (247/105:ℝ)) :=
  two_sampling_laws ordinary_prime_count

theorem ordinary_semiprime_remainder :
    ∀ᶠ X : ℕ in atTop, (1/24:ℝ) ≤ ((remainder X).card:ℝ)*(log X)^2/X ∧
      ((remainder X).card:ℝ)*(log X)^2/X≤8300 :=
  secondary_range ordinary_prime_count

theorem ordinary_semiprime_correction :
    Tendsto (fun X : ℕ => (mass X)^2*failure 2 X-(247/105)*mass X) atTop (𝓝 correction) :=
  reciprocal_second_order ordinary_prime_count

#print axioms ordinary_semiprime_rates
#print axioms ordinary_semiprime_remainder
#print axioms ordinary_semiprime_correction

end Green51SemiprimeReadouts
```

Run the notebook replay on `Green51SemiprimeSamplingLaws` in the pinned Formal Conjectures environment. For the unconditional replay, extract the theta natural-prime bridge, the exceptional-row-size bridge and the block above into a writable notebook snapshot as `ThetaPNTCorollaries`, `Green51OrdinaryRootSizes` and `Green51OrdinarySemiprimeLaws`. Use the same PNT source and build paths documented for the exceptional-row-size proof, with `Green51OrdinarySemiprimeLaws` as the replay target.
