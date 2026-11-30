# Ramanujan tau on dilated inputs

For each positive integer $d$, let $b$ be the product of the primes $p$ with $\tau(p)=0$ for which $v_p(d)$ is odd. At **every** integer cutoff $X\ge0$,

$$
\#\{1\le n\le X:\tau(dn)\ne0\}
=\#\{1\le m\le\lfloor X/b\rfloor:\tau(m)\ne0\}.
$$

Thus the ordinary density of the nonzero coefficients on the sequence $d,2d,3d,\ldots$ is $D/b$. Here $D=\inf_K\prod_{p\le K,\,\tau(p)=0}p/(p+1)$ is the ordinary density on all positive integers. The ordinary zero density is $1-D$. These are statements on the power-series coefficients of the pinned [Ramanujan tau declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/RamanujanTau.lean#L68-L71). Lehmer's conjecture remains open. The formal result gives the product in terms of its unknown set of zero primes.

## Support and counting

Let $Z=\{p\text{ prime}:\tau(p)=0\}$. For a positive $n$, the coefficient is nonzero exactly when $v_p(n)$ is even at every $p\in Z$. In particular every positive square has a nonzero coefficient. The same exponent test gives an explicit bijection for the displayed equality: an admissible $n$ has the unique form $b m$, with $m$ admissible for the undilated problem. For a zero at any positive $d$, at least $M$ coefficients vanish among the first $d^2M$ indices. In fact $d(1+dj)$, for $0\le j<M$, are distinct such indices. Consequently the literal Lehmer statement is equivalent to ordinary zero density zero. A prime zero $p$ gives the sharper asymptotic lower bound $1-D\ge 1/(p+1)$. [Exact counts](TauDilationCounts.lean) · [Progression bound](TauZeroProgressions.lean) · [Prime-zero lower bound](TauCoefficientDensity.lean)

For any set $P$ of primes, write $G_P(X)$ for the count up to $X$ with all $P$-valuations even. Inserting a new prime gives the exact recurrence $G_S(X)=G_{S\cup\{p\}}(X)+G_{S\cup\{p\}}(\lfloor X/p\rfloor)$. The corresponding finite density is $\prod_{p\in S}p/(p+1)$. Write $D_K$ for the product through $K$, and $D_P$ for its infimum. If $D_P>0$, the relative counting loss on removing the truncation lies between $0$ and $D_K/D_P-1$ uniformly at every $X>0$. If $D_P=0$, comparison with each finite truncation already implies density zero. This also proves convergence when no information on the abundance of zero primes is available. [Finite recurrence](TauParityCounts.lean) · [Finite density](TauFinitePrimeDensities.lean) · [Infinite limit](TauInfiniteParityDensity.lean)

The Euler product is classical. Rouse and Thorner give it in (1.4) and develop bounds in §9, with credit to Serre. The prime-power nonvanishing and parity facts also belong to the classical literature. This notebook formalizes the support, density, finite truncation bound and exact dilation count. It supplies no numerical estimate for $D$. [Rouse–Thorner](https://arxiv.org/pdf/1305.5283#page=6) · [Murty–Murty–Shorey](https://www.numdam.org/item/BSMF_1987__115__391_0/)

## Upstream comparison and replay

Gallium71's accepted OMA reduction supplies the nonzero-prime power lemma and the congruence for powers of 23. yhay81's three accepted proofs supply coprime multiplicativity, the prime-power Hecke recurrence and the mod-691 congruence. The comparison below combines their results with the notebook's general counting lemmas. The first theorem uses `type_of%` on the pinned conjecture. The zero set, both counts and the other conclusions use the original `RamanujanTau.τ`. [Reduction](https://github.com/lefttosolve2/open-math-agents/pull/35484) · [Multiplicativity](https://github.com/lefttosolve2/open-math-agents/pull/43497) · [Recurrence](https://github.com/lefttosolve2/open-math-agents/pull/43694) · [Congruence](https://github.com/lefttosolve2/open-math-agents/pull/42411)

On 2026-11-30 the Left to Solve index contained the three Hecke/congruence substeps and three nested H4 substeps. The two closed DeepMind PRs titled as solutions explicitly retain `sorryAx`. Neither was merged. The open coefficient calculation concerns $\tau(2)$ alone. These comparisons leave the positive-index Lehmer problem open. [Solved index](https://lefttosolve.com/api/solved) · [DeepMind PR 2555](https://github.com/google-deepmind/formal-conjectures/pull/2555) · [DeepMind PR 3079](https://github.com/google-deepmind/formal-conjectures/pull/3079) · [Coefficient calculation](https://github.com/google-deepmind/formal-conjectures/pull/7890)

The self-contained notebook chain replays with `lake env python3 "$runner" TauDilationCounts` from the pinned Formal Conjectures checkout, where `runner` is the notebook's absolute `scripts/replay-research` path. To reproduce the additional comparison, build the following public Git blobs in order from the OMA repository on the same pin. Each of the three proof files originally publishes its result as `OMA.solution`. For the last two files rename just the single declaration header `theorem OMA.solution :` to the indicated export so all three proofs can coexist.

| OMA source | Git blob | Lean module | Export |
| --- | --- | --- | --- |
| Reduction R1 | `440076db6c338d6b2743782c62c0d3bc68e2d115` | `OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1` | Original |
| Proof R1.H1 | `0b5c0225092dc5368ce466822fc57b1a8b0d8686` | `accepted.HeckeMultiplicativity` | `OMA.solution` |
| Proof R1.H2 | `4a45acc60a2fc70d5db44e32f701e3cd1fd61fa8` | `accepted.HeckeRecurrence` | `OMA.recurrenceSolution` |
| Proof R1.H3 | `737341bbabaf8ab55d2a630c609e1a6d7e26f10c` | `accepted.Tau691` | `OMA.congruenceSolution` |

The independent replay rebuilt the canonical source (Git blob `53058f9a7b0a4d7f33e3310b509c98f909d46e6e`), these four external sources, ten notebook modules and the literal comparison below. All 16 objects passed exact-module kernel replay. All 52 axiom reports, including the nine in the comparison, used only `propext`, `Classical.choice` and `Quot.sound`. Lean 4.33.1, DeepMind `f606af160664c5a10952e9a957b100a1cd45bbeb`.

```lean
import TauDilationCounts
import accepted.HeckeMultiplicativity
import accepted.HeckeRecurrence
import accepted.Tau691

/-! # Transfer of the accepted Hecke identities to the pinned Ramanujan coefficients -/

namespace RamanujanTau.ZeroDensity.Published
open OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1 Filter
open scoped Topology

theorem original_iff_density_zero : (type_of% RamanujanTau.lehmer_ramanujan_tau) ↔
    Tendsto (fun X : ℕ => (zeroCount X : ℝ) / X) atTop (𝓝 0) :=
  lehmer_iff_density_zero OMA.solution

theorem nonzero_iff_even (n : ℕ) (hn : 0 < n) : τ n ≠ 0 ↔ EvenAt zeroPrimes n := by
  refine support_iff OMA.solution (fun _ hp h => nonzero_prime_power OMA.recurrenceSolution
    OMA.congruenceSolution hp h) ?_ n hn
  intro p hp hz
  apply OMA.recurrenceSolution p hp
  rintro rfl
  have e : (0 : ZMod 23) = 1 := by simpa only [pow_one,hz,Int.cast_zero] using tau_pow_23 1
  exact (by decide : (0 : ZMod 23) ≠ 1) e

theorem square_nonzero (n : ℕ) (hn : 0 < n) : τ (n^2) ≠ 0 := by
  apply (nonzero_iff_even _ (pow_pos hn 2)).mpr
  intro p _
  refine ⟨n.factorization p,?_⟩
  simp [Nat.factorization_pow,two_smul]

theorem ordinary_densities :
    Tendsto (fun X : ℕ => (nonzeroCount X:ℝ)/X) atTop (𝓝 (density zeroPrimes)) ∧
    Tendsto (fun X : ℕ => (zeroCount X:ℝ)/X) atTop (𝓝 (1-density zeroPrimes)) :=
  coefficient_densities nonzero_iff_even

theorem original_dilations (d : ℕ) (hd : 0 < d) :
    (∀ X, dilationCount d X = nonzeroCount (X/multiplier zeroPrimes d)) ∧
    Tendsto (fun X : ℕ => (dilationCount d X:ℝ)/X) atTop
      (𝓝 (density zeroPrimes / multiplier zeroPrimes d)) :=
  ⟨fun X => exact_dilation_count nonzero_iff_even d X hd,dilation_density nonzero_iff_even d hd⟩

#print axioms OMA.solution
#print axioms OMA.recurrenceSolution
#print axioms OMA.congruenceSolution
#print axioms OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1.nonzero_prime_power
#print axioms RamanujanTau.ZeroDensity.Published.ordinary_densities
#print axioms RamanujanTau.ZeroDensity.Published.original_dilations
#print axioms RamanujanTau.ZeroDensity.Published.original_iff_density_zero
#print axioms RamanujanTau.ZeroDensity.Published.nonzero_iff_even
#print axioms RamanujanTau.ZeroDensity.Published.square_nonzero
end RamanujanTau.ZeroDensity.Published
```
