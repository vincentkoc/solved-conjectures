# Centered theta-product signs at prime gap moduli

Let \(R(p)=S(p)/p-\tfrac12\log p\) and let \(B\) be its ordinary mean over all primes. Fix \(1/6<\theta\le1\). For any prime \(q\equiv3\bmod4\), let \(C_q\ne0\) be the prime mean of the Legendre symbol \((p/q)\) times \(R(p)\). There is a nonzero \(d\bmod q\) such that the following hold for every integer length schedule \(X^\theta\le H(X)\le X\) eventually.

Give equal weight to pairs of primes \(X<p\le2X\) and \(p<r\le p+H(X)\) with the indicated gap residue \(r-p\bmod q\). The mean of \((R(p)-B)(R(r)-B)\) has a limit \(A_q\ge C_q^2>0\) on the zero residue. On the two nonzero residues \(d,-d\) it has the same limit \(B_{q,d}\le-C_q^2/(q-2)<0\). The residue \(d\) is fixed independently of the length schedule. Such prime moduli exceed every given bound. The normalization divides by the actual number of pairs of primes in each gap class. [Prime-modulus theorem and unboundedness](ThetaPrimeGapSigns.lean) · [Legendre coefficient](ThetaPrimeSpectrum.lean) · [Exact case modulo three](NEARBY-PRIME-PAIRS.md) · [Pinned integer sum](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

## Kernel replay

Independent Lean 4.33.1 replay checked 245 modules, including the 227 notebook sources, the pinned DeepMind source, and the 15 external prime-number theorem modules and two documented bridges. All 734 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Additive differences of progression means

For any fixed modulus \(q\ge1\), define \(u(a)=0\) on nonunits. On units, let \(u(a)\) be the mean of \(R-B\) in the progression \(a\bmod q\), divided by \(\varphi(q)\). Then \(\sum_a u(a)=0\). Define \(w(a)=1/\varphi(q)\) on units and zero elsewhere. With \(K_f(d)=\sum_{a\bmod q} f(a)f(a+d)\), the signed gap total times \((\log X)^2/(XH)\) tends to \(K_u(d)\). The equally scaled pair count tends to \(K_w(d)\). To prove these formulas, group the pairs by their first residue. The second residue is then fixed. The two-class product law identifies each cell contribution, and the nonunit cells are empty once \(X\ge q\). [Prime class table](ThetaAdditiveGapTable.lean) · [Signed gap totals](ThetaAdditiveGapLimit.lean) · [Gap counts](ThetaAdditiveGapCounts.lean)

For prime \(q\), \(K_w(0)=1/(q-1)\) and \(K_w(d)=(q-2)/(q-1)^2\) at \(d\ne0\). The Legendre character has squared norm \(q-1\), so Cauchy–Schwarz gives \((q-1)K_u(0)\ge C_q^2\). Translation gives \(K_u(-d)=K_u(d)\) and \(\sum_d K_u(d)=(\sum_a u(a))^2=0\). At least one nonzero residue therefore satisfies \(K_u(d)\le-K_u(0)/(q-1)\). Dividing by the two explicit masses yields the stated bounds. [Finite additive identities](ThetaAdditiveGapKernel.lean) · [Quadratic projection and sign bounds](ThetaPrimeGapObstruction.lean)

## Hypotheses and comparison

The Lean transfer retains the ordinary almost-all short-interval progression count. Koukoulopoulos's Theorem 1.2 gives this input for fixed moduli above the one-sixth threshold; the existing window theorem documents the change from weighted to ordinary counts. The fixed-progression global prime theorem is supplied by the bridge below. The result treats all positive displacements up to \(H\) within fixed residue classes. The displacement within the class can vary with \(X\). Pointwise positivity of the original sum at every odd prime remains open. [Koukoulopoulos](https://arxiv.org/pdf/1405.6592#page=3) · [Almost-all window transfer](ALMOST-ALL-PRIME-WINDOWS.md) · [Original conjectures](https://arxiv.org/abs/2501.03234) · [DeepMind pointwise reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [OMA finite range](https://github.com/lefttosolve2/open-math-agents/pull/34398) · [Independent Hardy-sum identity](https://github.com/umaia1234/agentic-conjectures/pull/65) · [LTS target](https://lefttosolve.com/p/Arxiv.2501.03234.conjecture_4_2.R1.H1)

```lean
import ThetaPrimeGapSigns
import ThetaPNTCorollaries

/-! Prime-normalized signed gap limits with the global progression PNT discharged. -/
namespace Arxiv.«2501.03234».ThetaPrimeGapSignsPNT
open ThetaAlmostPrimeDistribution ThetaPNTCorollaries

theorem original (h : DistributionInput) {θ : ℝ} (hθ : 1/6<θ) (ht : θ≤1) : ThetaPrimeGapSigns.Statement θ :=
  ThetaPrimeGapSigns.original h progression_mangoldt hθ ht

theorem unbounded (h : DistributionInput) {θ : ℝ} (hθ : 1/6<θ) (ht : θ≤1)
    (Q : ℕ) : ∃ q>Q,∃ hq : q.Prime,q%4=3 ∧ @ThetaPrimeGapSigns.Signed θ q ⟨hq⟩ :=
  ThetaPrimeGapSigns.unbounded h progression_mangoldt hθ ht Q

#print axioms original
#print axioms unbounded
end Arxiv.«2501.03234».ThetaPrimeGapSignsPNT
```

Codex assisted with the derivation and Lean formalization.
