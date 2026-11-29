# The signed gain between two growing even-CF depths

For odd \(p\), write \(H=\log\log p\), \(t_0=\lfloor\log p/H^2\rfloor\), and \(t_1=\lfloor\log p/(2H)\rfloor\). Write \(P_t(p)\) for the OMA signed even-continued-fraction prefix summed over even numerators. On the complete odd grid,
\[
 \frac{P_{t_1}(p)-P_{t_0}(p)}{p}
   =\frac{\log H-\log 2}{2}+o(1).
\]
Thus the additional signed contribution eventually exceeds \(A p\) for every fixed real \(A\). This holds in particular along all primes congruent to one modulo eight. Individual depth increments admit either sign. [Earlier growing-depth bound and arithmetic definitions](GROWING-DEPTH-PREFIX.md) · [Exact H2 source](https://github.com/lefttosolve2/open-math-agents/pull/28015)

## The additive constant

Let \(h_n\) be the \(n\)-fold signed transfer of the constant density \(1\), \(m_n=\int_0^1h_n(x)\,dx\), and \(\delta_n=1/(n+1)-m_n\). The series \(\Delta=\sum_{n\ge0}\delta_n\) converges, all its terms are nonnegative, and \(\Delta\ge1/12\). With \(\gamma\) denoting Euler's constant, the real prefix integral satisfies \(I_t=\log t+\gamma-\Delta+o(1)\). Consequently
\[
 \frac{P_{t_0}(p)}p=\frac H2-\log H+\frac{\gamma-\Delta}{2}+o(1),
 \qquad
 \frac{P_{t_1}(p)}p=\frac{H-\log H}{2}+\frac{\gamma-\Delta-\log2}{2}+o(1).
\]
The additive constant cancels in the difference. Let \(D=(\gamma-\Delta-\log2)/2\). If \(S(p)\le Ap\), then eventually on such odd denominators \((P_{t_1}(p)-S(p))/p>(H-\log H)/2+b-A\) for every fixed \(b<D\). Conversely, an eventual bound \(P_{t_1}(p)-S(p)\le Cp\) on odd primes gives \(S(p)/p>(H-\log H)/2+b\) eventually for every \(b<D-C\). The OMA hypothesis H3 implies this one-depth assumption. Bounding the overshoot pointwise remains open. [Parent reduction and H3](https://github.com/lefttosolve2/open-math-agents/pull/21388) · [Pinned original sum and conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Original paper](https://arxiv.org/abs/2501.03234)

## Kernel replay

Independent Lean 4.33.1 replay checked 34 modules, including the 22 notebook sources, the pinned DeepMind source, three external OMA modules and eight exact prefix adapters. All 70 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Why the defect is summable

The classical even-CF invariant density gives a convenient interval length \(\ell(a,b)=\int_a^b(1-x^2)^{-1}dx\). Summing over a finite inverse alphabet contracts this length. The successive signed densities therefore satisfy \(h_k(b)-h_k(a)\le2k\ell(a,b)\). Comparing the interlaced inverse branches near \(y=1\) bounds the neutral-branch defect there by \(C(k+1)(1-y)\). Its uniform height is at most \((k+2)^{-2}\). For its integral over \([1-1/(s+1),1]\), combining the two bounds gives the summable majorant \(C[(k+1)(s+1)]^{-5/4}\). The antidiagonal sums of these integrals give \(\delta_{n+1}\). The first omitted pair integrates to \(1/12\). [Signed transfer and neutral branch](SHARP-ECF-PREFIX.md) · [Schweiger's invariant density as stated by Cellarosi, Theorem 1.1](https://arxiv.org/pdf/0802.4459#page=4) · [Hardy sums and continued fractions](https://doi.org/10.1007/s12188-024-00283-3)

For the second grid choose \(t=t_1\) and alphabet cutoff \(K=t^2\lfloor H\rfloor\). The uncovered contribution is \(O(1/H)\). For all sufficiently large \(p\), the number of cells \((2K)^t\) is at most \(p e^{-t}\), so their total rounding cost tends to zero after multiplication by \(t/p\).

## Exact source adapters

Use the immutable parent, H1 and H2 sources and namespace enclosure documented in the [real-prefix note](SHARP-ECF-PREFIX.md), followed by the adapters from the [growing-depth note](GROWING-DEPTH-PREFIX.md). Compile the two adapters below in order. They compare directly with the OMA arithmetic recursor, the H3 predicate and the pinned DeepMind sum.

### ThetaCenteredOddPrefix

```lean
import ThetaCriticalGridBudget
import ThetaPrefixHarmonicDeficit
import ThetaGrowingOddPrefix

/-! Centered asymptotics on the complete odd-denominator grid, at two growing depths. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaCenteredOddPrefix
open ThetaCriticalPrefixDepth ThetaCriticalGridBudget ThetaPrefixHarmonicDeficit
open ThetaGrowingOddPrefix ThetaExplicitPrefixDepth ThetaSharpOMAPrefix ThetaEffectiveOddPrefix
open ThetaSharpPrefixGrid ThetaPrefixGridEvidence.ThetaLongHaul

def deep (p : ℕ) : ℝ := (depthPrefixSum (chosen p) p : ℝ)
def offset : ℝ := eulerMascheroniConstant-total
def center (p : ℕ) : ℝ := (u p-log (u p))/2

theorem real_mean : Tendsto (fun t : ℕ => mean t - log t) atTop (𝓝 offset) := by
  simpa only [exact_sum,offset] using centered

theorem comparison :
    Tendsto (fun m => deep (denom m)/(denom m : ℝ) - mean (chosen (denom m))/2) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (ThetaCriticalGridBudget.vanishes.comp denom_top)
  filter_upwards [(chosen_top.comp denom_top).eventually_gt_atTop 0,
    (floor_top.comp denom_top).eventually_gt_atTop 0] with m ht hj
  have h := estimate (digits (denom m)) (chosen (denom m)) m (ht.trans_le (digit_bound ht hj))
  simpa only [Function.comp_apply,deep,denom,grid,ThetaCriticalGridBudget.error,number,ThetaCriticalGridBudget.digits,chosen,u,Real.norm_eq_abs] using h

theorem critical : Tendsto (fun m => deep (denom m)/(denom m : ℝ) - center (denom m)) atTop
    (𝓝 ((offset-log 2)/2)) := by
  have hs := log_shift.comp (loglog_top.comp denom_top)
  have hr := real_mean.comp (chosen_top.comp denom_top)
  have h := comparison.add ((hr.add hs).div_const 2)
  rw [zero_add,← sub_eq_add_neg] at h
  apply h.congr
  intro m
  simp only [Function.comp_apply,center,u,chosen]
  ring

private theorem shallow_shift :
    Tendsto (fun v : ℝ => log (level v)-v+2*log v) atTop (𝓝 0) := by
  have ratio : Tendsto (fun v => (level v : ℝ)/smooth v) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp smooth_top
  have h := (continuousAt_log one_ne_zero).tendsto.comp ratio
  rw [log_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),level_top.eventually_gt_atTop 0] with v hv ht
  have hp : 0 < smooth v := div_pos (exp_pos _) (by positivity)
  change log ((level v : ℝ)/smooth v) = _
  rw [log_div (by exact_mod_cast ht.ne' : (level v : ℝ) ≠ 0) hp.ne']
  unfold smooth
  rw [log_div (exp_pos _).ne' (by positivity),log_pow,log_exp]
  ring

theorem shallow : Tendsto (fun m => signedPrefix (denom m)/(denom m : ℝ) -
    (u (denom m)/2-log (u (denom m)))) atTop (𝓝 (offset/2)) := by
  have hs := shallow_shift.comp (loglog_top.comp denom_top)
  have hr := real_mean.comp (depth_top.comp denom_top)
  have h := absolute_comparison.add ((hr.add hs).div_const 2)
  rw [add_zero,zero_add] at h
  apply h.congr
  intro m
  simp only [Function.comp_apply,depth,u]
  ring

theorem gain : Tendsto (fun m => (deep (denom m)-signedPrefix (denom m))/(denom m : ℝ) -
    (log (u (denom m))-log 2)/2) atTop (𝓝 0) := by
  have h := (critical.sub shallow).add_const (log 2/2)
  convert h using 1
  · ext m
    unfold center
    ring
  · congr 1
    ring

theorem grows : Tendsto (fun m => (deep (denom m)-signedPrefix (denom m))/(denom m : ℝ)) atTop atTop := by
  have hl : Tendsto (fun m => log (u (denom m))-log 2) atTop atTop := by
    simpa only [sub_eq_add_neg,u,Function.comp_apply] using (tendsto_log_atTop.comp (loglog_top.comp denom_top)).atTop_add (tendsto_const_nhds (x := -log 2))
  have h := (hl.atTop_div_const (by norm_num : (0 : ℝ) < 2)).atTop_add gain
  apply h.congr
  intro m
  dsimp only [u]
  ring

#print axioms real_mean
#print axioms critical
#print axioms shallow
#print axioms gain
#print axioms grows
end Arxiv.«2501.03234».ThetaCenteredOddPrefix
```

### ThetaCenteredOvershoot

```lean
import ThetaCenteredOddPrefix
import ThetaSingleDepthOvershoot

/-! Exact centered overshoot obstruction and conditional lower bound for the pinned sum. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaCenteredOvershoot
open ThetaCenteredOddPrefix ThetaGrowingOddPrefix ThetaCriticalPrefixDepth ThetaCriticalGridBudget
open ThetaPrefixGridEvidence.ThetaLongHaul

def AtDepth (C : ℝ) : Prop := ∀ᶠ p : ℕ in atTop, p.Prime → Odd p →
  deep p ≤ (S p : ℝ)+C*p

theorem of_H3 (h : OMA.R_Arxiv_2501_03234_conjecture_4_4_R1.H3) :
    ∃ C : ℝ, 0 ≤ C ∧ AtDepth C := by
  obtain ⟨C,hC,bound⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [eligible] with p hp hprime hodd
  simpa only [deep,depthPrefixSum,RealECF.ecfPrefix_eq_explicit_rec] using
    bound p hprime hodd (chosen p) hp

theorem obstruction (A b : ℝ) (hb : b < (offset-log 2)/2) :
    ∀ᶠ p : ℕ in atTop, Odd p → (S p : ℝ) ≤ A*p →
      center p+b-A < (deep p-(S p : ℝ))/p := by
  have he := along_odd (P := fun p => b < deep p/p-center p) (critical.eventually (lt_mem_nhds hb))
  filter_upwards [he,eventually_gt_atTop (0 : ℕ)] with p h hp ho hs
  have hpos := (Nat.cast_pos.mpr hp : (0 : ℝ)<p)
  have hS := (div_le_iff₀ hpos).mpr hs
  rw [sub_div]
  linarith [h ho]

theorem original_lower {C : ℝ} (hC : AtDepth C) (b : ℝ) (hb : b < (offset-log 2)/2-C) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Odd p → center p+b < (S p : ℝ)/p := by
  have he := along_odd (P := fun p => b+C < deep p/p-center p)
    (critical.eventually (lt_mem_nhds (show b+C < (offset-log 2)/2 by linarith)))
  filter_upwards [he,hC,eventually_gt_atTop (0 : ℕ)] with p h h' hp hprime ho
  have hpos := (Nat.cast_pos.mpr hp : (0 : ℝ)<p)
  have hh : deep p/p ≤ (S p : ℝ)/p+C := by
    rw [div_le_iff₀ hpos,add_mul,div_mul_cancel₀ _ hpos.ne']
    exact h' hprime ho
  linarith [h ho]

theorem aggregate_positive (A : ℝ) :
    ∀ᶠ p : ℕ in atTop, Odd p → A*p < deep p-signedPrefix p := by
  have he := along_odd (P := fun p => A < (deep p-signedPrefix p)/p) (grows.eventually_gt_atTop A)
  filter_upwards [he,eventually_gt_atTop (0 : ℕ)] with p h hp ho
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hp : (0 : ℝ)<p)).mp (h ho)

#print axioms of_H3
#print axioms obstruction
#print axioms original_lower
#print axioms aggregate_positive
end Arxiv.«2501.03234».ThetaCenteredOvershoot
```
