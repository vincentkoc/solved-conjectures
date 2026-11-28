# Persistent bias of theta residuals in three-prime representations

Put \(F(p)=S(p)/p-\tfrac12\log p\) for the pinned integer sum. For an odd target \(n\) and fixed \(0<\theta<1\), let \(A_n\) be the primes within \(n^\theta\) of \(n/3\). Write \(T_n\) for the ordered triples from \(A_n^3\) with sum \(n\), and define
\[
 B_\theta(n)=|T_n|^{-1}\sum_{(a,b,c)\in T_n}F(a).
\]
Each representation has equal weight. The subsequent average over prime targets gives each target equal weight, irrespective of its number of representations. Write \(D\) for the ordinary prime mean of \(F\), and \(C\) for the prime mean of \(\chi_3 F\), where \(\chi_3\) is the nonprincipal character modulo three. Earlier notebook proofs evaluate both constants and give \(C\ge 968/(375\pi^2)>0\). [Pinned definition of \(S\)](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Diagonal coefficient](ThetaDiagonalConstant.lean) · [Signed coefficient](ThetaCharacterCoefficient.lean)

Under the ordinary inputs below, the means of \(B_\theta(p)\) over prime targets \(p\equiv1,2\pmod3\), with each class normalized by its own prime count, tend respectively to \(D+C/3\) and \(D-C/3\). For every \(\varepsilon>0\) there are two fixed reduced progressions, refining \(1\) and \(2\bmod3\), on which every sufficiently large odd target satisfies respectively
\[
 B_\theta(n)>D+C/3-\varepsilon,\qquad B_\theta(n)<D-C/3+\varepsilon.
\]
Both moduli are divisible by six. The bounds apply throughout the selected progressions. Their refinements may depend on \(\varepsilon\). [Canonical class limits](ThetaTernaryClassMeans.lean) · [Persistent progressions](ThetaPersistentTernaryBias.lean)

A continuous real function on the odd profinite integers approximates \(B_\theta(n)\) with error tending to zero uniformly over all large odd \(n\). Thus along any sequence of odd targets tending to infinity and converging in every fixed modulus, the summand mean converges. The separated progressions show the continuous profile is nonconstant. [Prime summand profile](ThetaTernaryResidualProfile.lean) · [Continuous extension](ThetaOddTargetProfiles.lean)

## Kernel replay

Independent Lean 4.33.1 replay checked 191 modules, including the 173 notebook sources, the pinned DeepMind source, and the 15 external prime-number theorem modules and two documented bridges. All 634 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Finite bias and transfer

For \(M\) divisible by three, let \(K_Mg(u)\) be the mean of \(g(a)\) over unit triples \(a+b+c=u\pmod M\). For a unit target, multiplication by \(u\) identifies these triples with the triples summing to \(1\). If three units sum to \(1\bmod3\), two have character \(+1\) and one has character \(-1\). Summing over the three cyclic permutations gives a first-coordinate character mean of exactly \(1/3\). Translation in the finite multiplicative unit group then gives
\[
 \mathbb E_u K_Mg(u)=\mathbb E_u g(u),\qquad
 3\,\mathbb E_u\chi_3(u)K_Mg(u)=\mathbb E_u\chi_3(u)g(u).
\]
These identities hold at finite level for every real test \(g\), without any assumption about primes. The same permutation calculation on ordinary triples gives \(3\sum_{(a,b,c)\in T}\chi_3(a)=|T|\chi_3(n)\) whenever every summand and the target are prime to three. Classical unweighted counts of sums of units modulo arbitrary integers are known. [Finite character identities](ThetaTernaryResidueKernel.lean) · [Ordinary triple identity](ThetaTernaryThreeBias.lean) · [Cancela–Jaume–Pastine–Videla, *Walks on Unitary Cayley Graphs and Applications*](https://arxiv.org/abs/1203.2473)

For a replacement \(g(a)\) of \(F(a)\), let \(d(a)=\#\{q\in A_n:n-a-q\in A_n,\ a+q\le n\}\). Each first-coordinate fibre has size \(d(a)\). Cauchy–Schwarz bounds the squared error in the unnormalized sum by \((\sum_a d(a)^2)\sum_a(F(a)-g(a))^2\). The same fixed periodic model gives arbitrarily small mean-square error both globally on the primes and in every sufficiently late admissible short interval. With \(R=n^\theta,\ L=1+\log n\), the ordinary estimates \(|T_n|L^3\ge bR^2\) and \(L^5\sum d(a)^2\le cR^3\) therefore bound the error in the normalized summand mean uniformly over the odd targets. For every tolerance the mean is eventually uniformly approximated by a fixed factorial-periodic function of \(n\). Any two such functions may be compared on each profinite residue pattern using arbitrarily large odd representatives. Their uniform limit is the stated profile. [Incidence bound](ThetaTernarySummandApproximation.lean) · [Simultaneous approximation](ThetaJointResidualPrediction.lean) · [Uniform transfer](ThetaPrimeSummandPrediction.lean)

## Exact analytic inputs

The Lean statements take the two ordinary three- and five-form estimates just displayed, short-interval prime counts in progressions at some exponent \(\beta<\theta\), and the normalized fixed-modulus ternary asymptotic \(\mathrm{OrdinaryResidues}(\theta)\). The last input says that for each fixed factorial modulus \(M\) and residue test \(g\), the ordinary summand average of \(g(p\bmod M)\) differs from \(K_Mg(n\bmod M)\) by \(o(1)\) uniformly over odd \(n\). The class limits also take the fixed-progression prime number theorem. The coefficient calculation uses the elementary theta kernel for \(\beta>3/4\), or the classical complete Weil bound for \(\beta>1/2\). These declarations are conditional and include no formal proof of the analytic prime-pattern theorems. [Three- and five-form estimates](CENTRAL-PRIME-TRIPLES.md) · [Short-interval normalization](SHORT-RESIDUAL-LAW.md) · [Fixed-progression PNT bridge](NATURAL-PRIME-MEAN.md)

Here is the paper comparison for the additional fixed-modulus hypothesis. For fixed unit residues \(a,b,c\) with \(a+b+c=n\bmod M\), write the first two primes as \(a+Mx,b+My\) and the third as \(n-a-b-Mx-My\). The three gradients are pairwise independent. The central constraints cut out a convex polygon of area comparable with \((R/M)^2\), with the same leading area in every compatible class. The affine constants are \(O_M(n)\). At primes dividing \(M\) all three values are forced units and the local factor is independent of the chosen unit triple. At primes outside \(M\), an invertible affine change of the two variables recovers the unrestricted local factor. For an odd prime \(\ell\), that factor is \(1+1/(\ell-1)^3\) when \(\ell\nmid n\), and \(1-1/(\ell-1)^2\) when \(\ell\mid n\). At \(2\) it is \(2\) for odd \(n\). The positive product has a uniform lower bound. Prime powers in these fixed classes contribute \(o(R^2)\) to the weighted count. There are \(O(\sqrt n\log n)\) prime powers of exponent at least two up to \(n\), and each fixes one coordinate with \(O(R)\) possibilities for the other. Logarithmic weights are uniformly \((1+o(1))\log(n/3)\). Dividing the finitely many equal class asymptotics by their sum yields exactly \(K_M\). The published prime-pattern theorem gives this comparison for \(\theta>5/8\). The later preprint gives \(\theta>3/5\). With ordinary short-interval Siegel–Walfisz at an intermediate \(\beta>7/12\), these ranges apply with the complete Weil bound. With the elementary theta kernel the joint range is \(3/4<\theta<1\). [Matomäki–Shao–Tao–Teräväinen, Theorem 1.7](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/higher-uniformity-of-arithmetic-functions-in-short-intervals-i-all-intervals/6DF08E2A3EFABB2DD0DA6CDA38649B18) · [Matomäki–Pandey–Pliego–Teräväinen–Wang, Theorem 1.8](https://arxiv.org/html/2610.09567v1#S1.Thmtheorem8) · [Thorner–Zaman](https://arxiv.org/pdf/2108.10878#page=3)

The pinned conjecture concerns individual values of \(S(p)\). The results here concern an explicitly normalized conditional mean of those same integer values over additive prime representations. The pointwise remainder reduction and its finite branches address different predicates. [Original paper](https://arxiv.org/pdf/2501.03234v3#page=4) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/34398) · [Left to Solve](https://www.lefttosolve.com/p/Arxiv.2501.03234.conjecture_4_2.R1.H1)

The following bridge uses the [pinned progression PNT](NATURAL-PRIME-MEAN.md) and the elementary theta kernel. Codex assisted with the derivation and Lean formalization.

```lean
import ThetaPersistentTernaryBias
import ThetaTernaryThreeBias
import ThetaPNTCorollaries

/-! Exact class means and persistent ternary biases with the elementary kernel and progression PNT. -/
namespace Arxiv.«2501.03234».ThetaPersistentTernaryPNT
open Filter Real ThetaPersistentTernaryBias ThetaTernaryResidualProfile ThetaFivePrimeMoment
open ThetaCharacterPrimeMeans ThetaNaturalPrimeMeans ThetaCharacterCoefficient ThetaDiagonalConstant
open ThetaPNTCorollaries ThetaCalibratedCone
open scoped Topology
noncomputable section

theorem means {β θ b C : ℝ} (hβ : 3/4<β) (hθ : β<θ) (htop : θ<1)
    (ord : ThetaLocalPrimeCounts.Ordinary β) (hb : 0<b) (hC : 0<C)
    (h₃ : ThetaAlmostEqualPrimeTriples.Ordinary θ 3 b) (h₅ : FivePrimeUpper θ C)
    (hr : OrdinaryResidues θ) :
    let f (p : ℕ) := summand θ p (fun a => (S a:ℝ)/a-log a/2)
    Tendsto (classMean 1 f) atTop (𝓝 (diagonalConstant+characterConstant/3)) ∧
    Tendsto (classMean 2 f) atTop (𝓝 (diagonalConstant-characterConstant/3)) ∧ 0<characterConstant :=
  ThetaTernaryClassMeans.original (e:=48) (by decide) le_rfl elementary_kernel
    (by norm_num at *;linarith only [hβ]) hθ htop ord hb hC h₃ h₅ hr progression_mangoldt

theorem persistent {β θ b C ε : ℝ} (hβ : 3/4<β) (hθ : β<θ) (htop : θ<1)
    (ord : ThetaLocalPrimeCounts.Ordinary β) (hb : 0<b) (hC : 0<C)
    (h₃ : ThetaAlmostEqualPrimeTriples.Ordinary θ 3 b) (h₅ : FivePrimeUpper θ C)
    (hr : OrdinaryResidues θ) (hε : 0<ε) :
    let f (p : ℕ) := summand θ p (fun a => (S a:ℝ)/a-log a/2)
    Region 1 (fun n => diagonalConstant+characterConstant/3-ε<f n) ∧
    Region 2 (fun n => f n<diagonalConstant-characterConstant/3+ε) ∧ 0<characterConstant :=
  ThetaPersistentTernaryBias.original (e:=48) (by decide) le_rfl elementary_kernel
    (by norm_num at *;linarith only [hβ]) hθ htop ord hb hC h₃ h₅ hr progression_mangoldt hε

#print axioms means
#print axioms persistent
end
end Arxiv.«2501.03234».ThetaPersistentTernaryPNT
```
