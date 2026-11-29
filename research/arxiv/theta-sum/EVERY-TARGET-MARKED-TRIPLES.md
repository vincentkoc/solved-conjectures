# Prescribed summand residuals at every large odd target

Let \(F(p)=S(p)/p-\tfrac12\log p\), and fix an arbitrary open interval \(J=(y-d,y+d)\) with \(d>0\). Under the ordinary prime-count hypotheses specified below, there exist constants \(B,\kappa>0\) such that **every sufficiently large odd** \(n\) has at least
\[
 \kappa\,\frac{n^\theta}{1+\log n}
\]
pairwise vertex-disjoint triples of distinct primes \(a,b,c\) with \(a+b+c=n\). All three primes lie within \(n^\theta\) of \(n/3\). All three satisfy \(|F(p)|<B\), and the designated first prime satisfies \(F(a)\in J\). The constants and the threshold may depend on the interval. The quantifier on \(n\) requires no target progression. Earlier prescribed-class packing put all three marks into \(J\) on a selected target progression. [Canonical sum](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Every-target packing](ThetaEveryTargetMarkedTriples.lean) · [All-three prescribed-class packing](PRESCRIBED-TRIPLE-RESIDUALS.md)

## Kernel replay

Independent Lean 4.33.1 replay checked 225 modules, including the 207 notebook sources, the pinned DeepMind source, and the 15 external prime-number theorem modules and two documented bridges. All 714 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## A uniform comparison with the ordinary primes

Write \(T_n\) for the ordered prime triples in the indicated window and \(B_\theta(n,\phi)=|T_n|^{-1}\sum_{(a,b,c)\in T_n}\phi(F(a))\). For every nonnegative one-Lipschitz \(\phi\), if the ordinary prime mean of \(\phi(F(p))\) is eventually at least \(L\), then \(B_\theta(n,\phi)>c\) for every sufficiently large odd \(n\), for each fixed \(c<L/2\). In particular, there is \(\alpha_J>0\) such that at least \(\alpha_J|T_n|\) representations have \(F(a)\in J\) throughout those targets. A nonnegative tent function supported in the closure of \(J\) has positive lower prime mean by the previously established ordinary full-support theorem. Its values vanish at the endpoints. [Lipschitz transfer](ThetaTernaryLipschitzModels.lean) · [Dominance and interval mass](ThetaTernaryMarginalSupport.lean) · [Full residual support on primes](ThetaFullResidualSupport.lean)

The factor \(1/2\) holds at **every finite modulus** without analytic assumptions. Take \(a\) uniformly among the units modulo \(M\) and compare this law to the first coordinate of a uniformly chosen unit triple summing to an odd target \(n\bmod M\). The latter probability is at least half the former probability at each unit residue. For an odd prime \(\ell\) and a unit target the number of completions of \(a\) is \(\ell-2+\mathbf{1}_{a=n}\). The minimum relative density is \(1-1/(\ell^2-3\ell+3)\). A zero target at an odd prime has constant relative density one; the unique unit in characteristic two also has density one for odd targets. The normalized point densities multiply under CRT. Passing from a modulus to its radical leaves the point density unchanged, including tests that distinguish the higher digits at the original modulus. [Finite density and fibres](ThetaFiniteSummandDensity.lean) · [Local prime densities](ThetaTernaryPrimeDensity.lean) · [Composite moduli](ThetaTernaryMarginalDensity.lean) · [Comparison of complete rows](ThetaTernaryRowMinorization.lean)

To bound the product uniformly, set \(\ell=2i+3\). For \(i\ge1\),
\[
 \frac1{4i^2+6i+3}\ \le\ \frac1{4i}-\frac1{4(i+1)} .
\]
Omitting a factor only increases the lower product. The loss from the factors with \(i\ge1\) is at most \(1/4\) by telescoping and the finite product inequality \(\prod(1-x_i)\ge1-\sum x_i\). At \(i=0\) the factor is \(2/3\). Together these give \(1/2\). This constant is a uniform bound; optimality is open here. Classical formulas count unmarked representations by units. [Product bound](ThetaTernaryMarginalProduct.lean) · [Cancela–Jaume–Pastine–Videla](https://arxiv.org/abs/1203.2473)

## Extraction and hypotheses

For a marked subfamily \(H\subseteq T_n\), deleting exceptional vertices and repeated coordinates loses at most the *absolute* number deleted from \(T_n\). The degree-square bound controls the former loss, and at most three times the size of the prime window controls the latter. Choosing \(B\) using the single-prime second moment and the lower count for \(H\) retains a positive proportion. A maximal disjoint family then gives the displayed packing. The proof uses \(F\) of the original integer \(S\) at all three coordinates. [Robust subfamily extraction](ThetaMarkedSubfamilyPacking.lean) · [Second-moment inputs](ThetaCentralResidualBudget.lean)

The Lean statement takes an exponent \(32\le e\le48\), its theta kernel, \(e/64<\beta<\theta<1\), ordinary short-interval AP counts at \(\beta\), the three-form lower count and five-form upper count, the normalized ternary fixed-residue asymptotic and the fixed-progression prime number theorem. The cited prime-pattern literature supplies the paper comparisons from the ternary profile note. The elementary theta range is \(\theta>3/4\); with the complete Weil bound the published comparison gives \(\theta>5/8\). These conditional additive conclusions leave the pointwise positivity conjecture open. [Exact ordinary inputs](PERSISTENT-TERNARY-BIAS.md) · [Matomäki–Shao–Tao–Teräväinen, Theorem 1.7](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/higher-uniformity-of-arithmetic-functions-in-short-intervals-i-all-intervals/6DF08E2A3EFABB2DD0DA6CDA38649B18) · [DeepMind reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/34398)

## Pinned PNT bridge

The specialization uses the elementary kernel and the checked fixed-progression prime number theorem. The ordinary short-interval and ternary hypotheses remain explicit. [Wiener theorem and pinned joint replay](NATURAL-PRIME-MEAN.md#joint-lean-replay)

```lean
import ThetaEveryTargetMarkedTriples
import ThetaPNTCorollaries

/-! Prime progression PNT specialization of the marked packing theorem. -/
namespace Arxiv.«2501.03234».ThetaEveryTargetTriplesPNT
open ThetaCalibratedCone ThetaTernaryResidualProfile ThetaFivePrimeMoment
open ThetaPNTCorollaries ThetaEveryTargetMarkedTriples
noncomputable section

theorem interval {β θ b C : ℝ} (hβ : 3/4<β) (hθ : β<θ) (htop : θ<1)
    (ord : ThetaLocalPrimeCounts.Ordinary β) (hb : 0<b) (hC : 0<C)
    (h₃ : ThetaAlmostEqualPrimeTriples.Ordinary θ 3 b) (h₅ : FivePrimeUpper θ C)
    (hres : OrdinaryResidues θ) (y : ℝ) {d : ℝ} (hd : 0<d) :
    ∃ b' : ℝ,0<b' ∧ Packed θ b' C y d :=
  ThetaEveryTargetMarkedTriples.original (e:=48) (by decide) le_rfl elementary_kernel (by norm_num at *;linarith only [hβ])
    hθ htop ord hb hC h₃ h₅ hres progression_mangoldt y hd

#print axioms interval
end
end Arxiv.«2501.03234».ThetaEveryTargetTriplesPNT
```

Codex assisted with the derivation and Lean formalization.
