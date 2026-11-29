# Popular difference subspaces for unrestricted cube inputs

Let \(r_A(z)\) count ordered pairs from \(A\subseteq\mathbb F_2^n\) with sum \(z\). Put \(L(n,b)=\sum_{j=0}^b\binom nj\). For \(c\ge0\), there is a constant \(\eta>0\) such that every sufficiently large \(n\) and every input of density strictly greater than \(1/2-c/\sqrt n\) admit an affine hyperplane of sums with
\[
 r_A(z)>\left\lfloor\frac{\eta\,2^n}{(n+1)\sqrt n}\right\rfloor
\]
**if and only if \(c<1/\sqrt{2\pi}\)**. The bound includes the endpoint in the failure range. [Threshold](popular-flat-transference/Green51PopularDensityWindows.lean) · [Ordinary hyperplane threshold](HAMMING-CRITICAL-COEFFICIENTS.md)

For any codimension \(b\), an ordinary affine-flat guarantee at coefficient \(d>c\) gives the same codimension at \(c\) for all integer popularity thresholds \(m\) satisfying \(mL(n,b)\sqrt n\le(d-c)2^n\). Conversely the case \(m=0\) recovers the ordinary guarantee. Thus the interiors of the coefficient ranges agree, including for those \(b\) whose ordinary endpoint is unknown. [Finite transfer](popular-flat-transference/Green51PopularFlatTransference.lean) · [Coefficient ranges](popular-flat-transference/Green51PopularDensityWindows.lean)

The conclusion can require a **linear** subspace. For any fixed \(c\) and \(\eta>0\), each \(b\ge1\) with \((18\log(3)(c+\eta)^2)^b<b!\) works at density at least \(1/2-c/\sqrt n\) and threshold \(mL(n,b)\sqrt n\le\eta\,2^n\). Such a \(b\) exists by factorial growth. This applies to arbitrary inputs. The earlier separator estimate sharpens a bound of Kohlmeyer and Kruer, whose proof Maxence Faldor formalized. Sanders' Theorem 1.2 gives popular subspaces when the input density is fixed. [Linear transfer](popular-flat-transference/Green51PopularLinearSpaces.lean) · [Factorial estimate](popular-flat-transference/Green51PopularSeparatorBudget.lean) · [Verified ordinary separator](WEIGHTED-CUBE-SEPARATORS.md) · [Sanders, *Popular difference sets*](https://combinatorialpress.com/article/ojac/vol5/Sanders1_2010.pdf)

## Finite certificate

The indicator of an affine flat of codimension at most \(b\) is a polynomial in the binary coordinates of degree at most \(b\). Evaluate the squarefree monomials on the rare directions \(E=\{z:r_A(z)\le m\}\). A basis of these evaluation rows selects \(B\subseteq E\) of size at most \(L(n,b)\). Every such flat meeting \(E\) already meets \(B\). Deleting at most \(m|B|\) points from \(A\) removes all sums in \(B\), so every flat of the required dimension surviving in the smaller ordinary sumset consists entirely of popular sums of the original set. This extends the polynomial obstruction argument to affine targets and includes its deletion cost. [Affine evaluation](popular-flat-transference/Green51AffineReadingForms.lean) · [Sample](popular-flat-transference/Green51AffineBlockingSamples.lean) · [Deletion](popular-flat-transference/Green51RareSumDeletion.lean)

Direct enumeration tested 328,762 rare-set and codimension combinations against the relevant flats in binary dimensions zero through four. A further 66,944 checks counted the actual representations, performed the deletions and checked each surviving flat against the original counts.

## Replay

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51PopularSeparatorBudget` from the pinned Formal Conjectures environment. The unconditional linear specialization below uses the seven independently replayable modules of the earlier separator proof. Add its prepared sources and the current notebook sources to one replay tree as in the separator instructions, save this snippet as `Green51PopularSeparatorApplication.lean` in that tree, and replay that module. [Separator source preparation](WEIGHTED-CUBE-SEPARATORS.md) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

```lean
import Green51PopularSeparatorBudget
import Green51SeparatorCodimension

namespace Green51PopularSeparatorApplication
open Green51PopularBlockers Real

theorem budget {c η : ℝ} {b : ℕ} (pos : 0 < b)
    (small : (18*log 3*(c+η)^2)^b < (b.factorial:ℝ)) : LinearPopular c b η :=
  linear_budget (Green51Separator.fixed_subspace pos small)

theorem every_coefficient (c η : ℝ) : ∃ b : ℕ, LinearPopular c b η :=
  all_linear (fun _ _ pos small => Green51Separator.fixed_subspace pos small) c η



end Green51PopularSeparatorApplication
```
