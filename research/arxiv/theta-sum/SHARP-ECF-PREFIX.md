# Sharp growth of signed even-continued-fraction prefixes

Let \(E_t\) be the full signed real prefix of depth \(t\) in the OMA reduction of the theta-sum growth conjecture, and put \(I_t=\int_0^1 E_t(x)\,dx\). Then
\[
 (t+1)(I_{t+1}-I_t)\longrightarrow1,\qquad I_t/\log t\longrightarrow1,
 \qquad I_t\leq H_t.
\]
Here \(H_t=\sum_{k=1}^t1/k\). For the arithmetic prefix sum over even numerators of an odd denominator \(2m+1\), the limit normalized by \((2m+1)\log t\), first in \(m\) and then in \(t\), is \(1/2\). The denominator threshold may depend on the depth.

The parent reduction uses this particular real recursor in H1. Its accepted proof gives a logarithmic lower bound with coefficient \(3/4\). Another submitted proof gives divergence by a cone minorant. H2 proves a fixed-depth grid limit. Its subsequently merged shorter proof removes unused declarations and gives the same limit. The remaining H3 asks for a uniform bound on the overshoot of the arithmetic prefix above the final \(S(p)\). The statements here leave H3 and pinned pointwise conjecture 4.4 open. [Parent](https://github.com/lefttosolve2/open-math-agents/pull/21388) · [Accepted H1](https://github.com/lefttosolve2/open-math-agents/pull/27960) · [Other H1 proof](https://github.com/lefttosolve2/open-math-agents/pull/28007) · [Accepted H2](https://github.com/lefttosolve2/open-math-agents/pull/28015) · [Shorter H2](https://github.com/lefttosolve2/open-math-agents/pull/63850) · [Pinned predicate](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Source paper](https://arxiv.org/abs/2501.03234) · [Continued fractions and Hardy sums](https://doi.org/10.1007/s12188-024-00283-3)

## Kernel replay

Independent Lean 4.33.1 replay checked 12 modules, including the 5 notebook sources, the pinned DeepMind source, three external OMA modules and three exact prefix adapters. All 21 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Proof

For a nonnegative increasing weight \(f\), put \(b(a)=a^{-2}f(a^{-1})\). The adjoint sums \(b(2j-x)-b(2j+x)\) over \(j\ge1\). The terms interlace on \([0,1]\), so the single branch \(Pf(x)=b(2-x)\) bounds the full adjoint \(L f\) from above, with equality at one. Writing \(h_k=L^k1\) and \(R_k=Ph_k-h_{k+1}\) gives
\[
 0\le h_k(x)\le[1+k(1-x)]^{-2},\qquad
 0\le R_k(x)\le(k+2)^{-2},\qquad R_k(1)=0.
\]
Each \(R_k\) is continuous. The first branch carries integration over \([1-1/(s+1),1]\) to integration over \([1-1/(s+2),1]\). Subtraction along this sequence expresses \(1/(n+1)-\int h_n\) as the sum over \(k+s=n-1\) of the integrals of \(R_k\) on the first interval. After scaling by \(n+1\), each fixed-end term tends to zero. On the two halves of the antidiagonal the summands are dominated by \(2/(1+\min(k,s))^2\). Dominated convergence gives the sharp first-order mass. The full weighted prefix recurrence identifies its successive increments with those masses.

## Exact source adapters

Use Lean 4.33.1 and the pinned formal-conjectures Lake environment. Compile the five notebook modules through `ThetaSharpPrefixMass`. The three OMA sources below are separate external inputs. The two accepted proofs both declare `OMA.solution` and overlapping prefix definitions. Enclose the body of H2 in `namespace ThetaPrefixGridEvidence` after its imports and close the namespace at end of file. All declarations and proofs inside the enclosure retain their text. Build the modules in the order shown.

- `OMAReductions.R_Arxiv_2501_03234_conjecture_4_4_R1`, original SHA-256 `c23818b8b4d5fed5482136a8b52c92dd5a872e5fa3a0b3f23ffa05fda2c103ce`. [Pinned source](https://github.com/lefttosolve2/open-math-agents/blob/36bd5968bbf53c048c92428a86482d98c6891f92/reductions/Arxiv.2501.03234.conjecture_4_4.R1.lean)
- `AcceptedH1`, original SHA-256 `58aa9d768a3db5f00bcaff6e00d08176f8eaec3add887a3da4a7826ae0aa55d4`. [Pinned source](https://github.com/lefttosolve2/open-math-agents/blob/80ab6b04114c4945bf7da8c37e9cab4ef0eac493/proofs/Arxiv.2501.03234.conjecture_4_4.R1.H1.lean)
- `IsolatedH2`, original SHA-256 `760aea19b325f23278290f6b07efaf53bcffed38ef78211fab100207ec8f4fb4`. [Pinned source](https://github.com/lefttosolve2/open-math-agents/blob/f1895661a61c9f61cdf1d0c7f2f4ff7685a88099/proofs/Arxiv.2501.03234.conjecture_4_4.R1.H2.lean)

The first adapter exchanges the full sum and the signed-prefix integral. The second exports the sharp mean and increment for the exact real recursor. The third checks the fixed-depth arithmetic limit against both definitions and exports the iterated quantifiers.

### ThetaPrefixOMA

```lean
import ThetaPrefixInterlacing
import AcceptedH1

/-! Exact duality for the signed prefix as defined in the pinned OMA reduction. -/
noncomputable section
open Set Filter MeasureTheory Topology
namespace Arxiv.«2501.03234».ThetaPrefixOMA
open ThetaPrefixInterlacing ThetaLongHaul.RealECF
open ThetaLongHaul.TransferCone (branch indexed_branch_cone)

theorem full_duality {w : ℝ → ℝ} (hw : ThetaPrefixInterlacing.Cone w) (t : ℕ) :
    (∫ x in (0 : ℝ)..1, w x * realPrefix (t+1) x) =
      (∫ x in (0 : ℝ)..1, w x) + ∫ x in (0 : ℝ)..1, full w x * realPrefix t x := by
  rw [weighted_series_identity t hw]
  congr 1
  let F (n : ℕ) (x : ℝ) := (left w n x - right w n x) * realPrefix t x
  let M (n : ℕ) := (w 1 * majorant n) * (t : ℝ)
  have hM : Summable M := (summable_majorant.mul_left (w 1)).mul_right (t : ℝ)
  have mem {x : ℝ} (hx : x ∈ uIoc (0 : ℝ) 1) : x ∈ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one] at hx
    exact ⟨hx.1.le,hx.2⟩
  have hF : ∀ n, IntervalIntegrable (F n) volume 0 1 := by
    intro n
    apply cone_weighted_integrable
    change ThetaLongHaul.TransferCone.Cone (branch (2*((n : ℝ)+1)) w)
    simpa only [Nat.add_zero, Nat.cast_add, Nat.cast_one] using indexed_branch_cone 0 n hw
  have hs : HasSum (fun n => ∫ x in (0 : ℝ)..1, F n x)
      (∫ x in (0 : ℝ)..1, full w x * realPrefix t x) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => M n)
    · exact fun n => (hF n).def'.aestronglyMeasurable
    · intro n
      filter_upwards with x hx
      have hi := mem hx
      obtain ⟨h0,h1,h2⟩ := between hw n hi
      have hle := (sub_le_self _ (h0.trans h1)).trans (left_bound hw n hi)
      unfold F
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr h2)]
      exact mul_le_mul hle (prefix_abs_le t x) (abs_nonneg _) ((sub_nonneg.mpr h2).trans hle)
    · exact ae_of_all _ fun _ _ => hM
    · exact intervalIntegrable_const
    · filter_upwards with x hx
      obtain ⟨hl,hr⟩ := sums hw (mem hx)
      exact (hl.sub hr).hasSum.mul_right _
  exact hs.tsum_eq

#print axioms full_duality

end Arxiv.«2501.03234».ThetaPrefixOMA
```

### ThetaSharpOMAPrefix

```lean
import ThetaSharpPrefixMass
import ThetaPrefixOMA

/-! The sharp logarithm and the one-step increment for the reduction's exact signed prefix. -/
noncomputable section
open Set Filter Finset MeasureTheory Topology
namespace Arxiv.«2501.03234».ThetaSharpOMAPrefix
open ThetaLongHaul.RealECF ThetaPrefixNeutralBranch ThetaSharpPrefixMass ThetaPrefixShrinkingIntervals

def mean (t : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, realPrefix t x

private def weighted (n t : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, density n x * realPrefix t x

private lemma weighted_step (n t : ℕ) : weighted n (t+1) = mass n + weighted (n+1) t := by
  simpa [weighted,mass,tailIntegral,start,density] using ThetaPrefixOMA.full_duality (density_cone n) t

private lemma weighted_diff (n t : ℕ) : weighted n (t+1) - weighted n t = mass (n+t) := by
  induction t generalizing n with
  | zero =>
    rw [weighted_step n 0]
    simp [weighted,realPrefix]
  | succ t ih =>
    rw [weighted_step n (t+1), weighted_step n t]
    have h := ih (n+1)
    rw [show n+1+t = n+(t+1) by omega] at h
    linarith

theorem increment (t : ℕ) : mean (t+1) - mean t = mass t := by
  simpa [weighted,density,mean] using weighted_diff 0 t

theorem exact_sum (t : ℕ) : mean t = ∑ k ∈ range t, mass k := by
  induction t with
  | zero => simp [mean,realPrefix]
  | succ t ih =>
    rw [sum_range_succ,← ih]
    linarith [increment t]

theorem sharp_increment :
    Tendsto (fun t : ℕ => ((t : ℝ)+1)*(mean (t+1) - mean t)) atTop (𝓝 1) := by
  simpa only [increment] using one_step

theorem sharp_logarithm : Tendsto (fun t : ℕ => mean t / Real.log t) atTop (𝓝 1) := by
  simpa only [exact_sum] using logarithmic

theorem harmonic_upper (t : ℕ) : mean t ≤ (harmonic t : ℝ) := by
  rw [exact_sum,← sum_reciprocal]
  apply sum_le_sum
  intro n _
  have h := transport n 0
  simp only [zero_add] at h
  have he := sum_nonneg (s := range n) (fun k _ => (error_mass (n-1-k) k).1)
  exact (le_add_of_nonneg_right he).trans_eq h

#print axioms sharp_increment
#print axioms sharp_logarithm
#print axioms harmonic_upper

end Arxiv.«2501.03234».ThetaSharpOMAPrefix
```

### ThetaSharpPrefixGrid

```lean
import ThetaSharpOMAPrefix
import IsolatedH2

/-! The depth limit of the fixed-depth odd-grid limits, with the arithmetic denominator. -/
noncomputable section
open Filter Topology
namespace Arxiv.«2501.03234».ThetaSharpPrefixGrid
open ThetaSharpOMAPrefix

def grid (t m : ℕ) : ℝ :=
  (ThetaPrefixGridEvidence.ThetaLongHaul.depthPrefixSum t (2*m+1) : ℝ) / ((2*m+1 : ℕ) : ℝ)

theorem fixed_depth (t : ℕ) : Tendsto (grid t) atTop (𝓝 ((1/2)*mean t)) := by
  have h := ThetaPrefixGridEvidence.ThetaLongHaul.RealECF.depthPrefixSum_normalized_tendsto t
  unfold grid mean
  simpa only [ThetaLongHaul.RealECF.realPrefix_eq_explicit_rec,
    ThetaPrefixGridEvidence.ThetaLongHaul.RealECF.realPrefix_eq_explicit_rec] using h

theorem iterated :
    Tendsto (fun t : ℕ => limUnder atTop (grid t) / Real.log t) atTop (𝓝 (1/2 : ℝ)) := by
  have e := sharp_logarithm.const_mul (1/2 : ℝ)
  simpa only [(fixed_depth _).limUnder_eq,mul_one,mul_div_assoc] using e

theorem quantifiers (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ᶠ m : ℕ in atTop, |grid t m / Real.log t - 1/2| < ε := by
  have outer := Metric.tendsto_nhds.mp iterated (ε/2) (by positivity)
  filter_upwards [outer] with t ht
  have inner := Metric.tendsto_nhds.mp ((fixed_depth t).div_const (Real.log t)) (ε/2) (by positivity)
  filter_upwards [inner] with m hm
  rw [(fixed_depth t).limUnder_eq] at ht
  rw [← Real.dist_eq]
  exact (dist_triangle _ (((1/2)*mean t)/Real.log t) _).trans_lt
    ((add_lt_add hm ht).trans_eq (by ring))

#print axioms fixed_depth
#print axioms iterated
#print axioms quantifiers

end Arxiv.«2501.03234».ThetaSharpPrefixGrid
```
