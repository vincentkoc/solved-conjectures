# A growing-depth signed theta prefix on every odd grid

For an odd denominator \(p\), put \(t=t(p)=\lfloor\log p/(\log\log p)^2\rfloor\). Let \(P_t(p)\) be the signed even-continued-fraction prefix summed over even numerators \(1\le a<p\), exactly as in H2 and H3 of the OMA reduction of conjecture 4.4. If \(I_t\) is the real signed-prefix integral, then along all odd denominators
\[
 P_t(p)/p-I_t/2\longrightarrow0,\qquad
 P_t(p)/(p\log\log p)\longrightarrow\tfrac12.
\]
The earlier H2 theorem takes the denominator limit at fixed depth. The depth here grows explicitly. Both limits apply in particular to primes in every fixed reduced odd-prime progression. [Sharp real prefix](SHARP-ECF-PREFIX.md) · [Accepted H2](https://github.com/lefttosolve2/open-math-agents/pull/28015) · [Shorter fixed-depth proof](https://github.com/lefttosolve2/open-math-agents/pull/63850) · [Exact parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/21388)

## Consequence for the original sum

For any fixed \(A\) and \(c<1/2\), every sufficiently large odd \(p\) with \(S(p)\le A p\) satisfies \(P_{t(p)}(p)-S(p)>c p\log\log p\). Conversely, if there exists a constant \(C\) such that \(P_{t(p)}(p)-S(p)\le Cp\) eventually on odd primes, then \(S(p)>c p\log\log p\) eventually on those primes for every \(c<1/2\). This implies the exact pinned conjecture 4.4. The proposed assumption concerns only this one depth. The original H3 implies it because \(t(p)^2\le p\) eventually. Neither overshoot estimate is proved here. [Pinned theta sum and conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Berndt, Bhat, Meyer, Xie and Zaharescu](https://arxiv.org/abs/2501.03234) · [Related row reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589)

## Kernel replay

Independent Lean 4.33.1 replay checked 25 modules, including the 15 notebook sources, the pinned DeepMind source, three external OMA modules and six exact prefix adapters. All 49 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Uniform finite bound

For every \(K\ge1\), depth \(t\), and odd denominator \(p\ge1\),
\[
 \left|P_t(p)/p-I_t/2\right|
 \le \frac{t}{2p}+t\left(\frac{4t}{3(2K+1)}+\frac{2(2K)^t}{p}\right).
\]
Retain the first \(K\) pairs of inverse branches. The remaining \((2K)^t\) open intervals have unique digit words, and the signed prefix is constant on each. The unsigned transfer preserves the classical infinite invariant density up to an explicit nonnegative tail. In the normalization \(w(x)=(1-x^2)^{-1}\), its truncated iterates from 1 are at most \(w\). Each step discards the interval \([0,(2K+1)^{-1}]\), on which \(w\le4/3\). Thus the discarded length after \(t\) steps is at most \(4t/[3(2K+1)]\). The invariant density is Schweiger's, as stated in Cellarosi's Theorem 1.1 with twice this normalization. [Cellarosi](https://arxiv.org/pdf/0802.4459#page=4) · [Hardy sums and even continued fractions](https://doi.org/10.1007/s12188-024-00283-3)

Rounding a real point downward to the even grid moves it by at most \(2/p\). Reserving that width at each left endpoint bounds the additional lost length by \(2(2K)^t/p\). The exact grid endpoint correction contributes \(t/(2p)\). With \(K=t^3\) and the displayed \(t(p)\), the full bound tends to zero. The sharp real-prefix logarithm then gives the leading coefficient.

## Exact source adapters

Use the same three immutable OMA sources, H2 namespace enclosure, and three source adapters as in the [sharp real-prefix note](SHARP-ECF-PREFIX.md). In particular the arithmetic numerator is the original H2 integer sum and the comparison in the last adapter is with the canonical DeepMind \(S\). Build the following adapters in order after the notebook modules. The first gives the finite bound, the second gives the unconditional growing-depth limits, and the third proves the conditional root and the unconditional obstruction.

### ThetaEffectiveOddPrefix

```lean
import ThetaPrefixRounding
import ThetaSharpPrefixGrid

/-! Effective finite-depth arithmetic even-grid bound for the OMA reduction's exact prefix. -/
noncomputable section
open Set Filter MeasureTheory Topology
namespace Arxiv.«2501.03234».ThetaEffectiveOddPrefix
open ThetaPrefixDigitCells ThetaPrefixWordMass ThetaPrefixAlphabetLoss ThetaSharpOMAPrefix ThetaSharpPrefixGrid
open ThetaPrefixGridEvidence.ThetaLongHaul.RealECF

theorem constant_prefix {K t : ℕ} (w : Word K t) {x y : ℝ}
    (hx : x ∈ (cell w).inside) (hy : y ∈ (cell w).inside) : realPrefix t x = realPrefix t y := by
  induction t generalizing x y with
  | zero => rfl
  | succ t ih =>
    rcases w with ⟨v,⟨i,b⟩⟩
    obtain ⟨a,ha,rfl⟩ := (represents _ _).mp hx
    obtain ⟨c,hc,rfl⟩ := (represents _ _).mp hy
    have e := ih v ha hc
    have ha' := Cell.unit ha
    have hc' := Cell.unit hc
    cases b
    · simp only [point,Bool.false_eq_true,if_false,ThetaPrefixCellIntegral.dec,
        prefix_plus t i.val a ha',prefix_plus t i.val c hc',e]
    · simp only [point,if_true,ThetaPrefixCellIntegral.inc,
        prefix_minus t i.val a ha',prefix_minus t i.val c hc',e]

lemma grid_round {p : ℕ} (hp : 0 < p) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    x-2/(p : ℝ) ≤ evenGrid p x ∧ evenGrid p x ≤ x := by
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp
  have hf := Nat.floor_le (show 0 ≤ (x/2)*(p : ℝ) from mul_nonneg (div_nonneg hx.1 (by norm_num)) hpos.le)
  have hl := Nat.lt_floor_add_one ((x/2)*(p : ℝ))
  unfold evenGrid
  constructor
  · rw [le_div_iff₀ hpos,sub_mul,div_mul_cancel₀ _ hpos.ne']
    linarith
  · rw [div_le_iff₀ hpos]
    linarith

theorem estimate (K t m : ℕ) (hK : 0 < K) :
    |grid t m - mean t / 2| ≤ (t : ℝ)/(2*((2*m+1 : ℕ) : ℝ)) +
      (t : ℝ)*((t : ℝ)*(4/3)*cutoff K + ((2*K)^t : ℕ)*(2/((2*m+1 : ℕ) : ℝ))) := by
  let p := 2*m+1
  have hp : 0 < p := by dsimp [p]; omega
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp
  have he := ThetaPrefixRounding.quadrature (t := t) hK (A := (t : ℝ)) (h := 2/(p : ℝ))
    (Nat.cast_nonneg _) (by positivity) (prefix_abs_le t) (fun w => fun {x y} hx hy => constant_prefix w hx hy)
    (Q := evenGrid p) (fun _ hx => grid_round hp hx) (prefix_intervalIntegrable t 0 1)
    (grid_prefix_intervalIntegrable t p 0 1)
  have hm : (∫ x in (0 : ℝ)..1, realPrefix t x) = mean t := by
    simp only [mean,realPrefix_eq_explicit_rec,ThetaLongHaul.RealECF.realPrefix_eq_explicit_rec]
  rw [hm] at he
  have hd := grid_discrete_error_bound t m
  change |grid t m - (1/2)*(∫ x in (0 : ℝ)..1, realPrefix t (evenGrid p x))| ≤ _ at hd
  have htri := abs_sub_le (grid t m) ((1/2)*(∫ x in (0 : ℝ)..1, realPrefix t (evenGrid p x))) (mean t/2)
  have heq (v : ℝ) : (1/2)*v - mean t/2 = (v-mean t)/2 := by ring
  rw [heq,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at htri
  dsimp only [p] at *
  linarith

#print axioms estimate

end Arxiv.«2501.03234».ThetaEffectiveOddPrefix
```

### ThetaGrowingOddPrefix

```lean
import ThetaEffectiveOddPrefix
import ThetaMovingPrefixBudget

/-! One explicit depth works simultaneously along all odd denominators in the original arithmetic grid. -/
noncomputable section
open Set Filter Topology Real
namespace Arxiv.«2501.03234».ThetaGrowingOddPrefix
open ThetaExplicitPrefixDepth ThetaSharpOMAPrefix ThetaSharpPrefixGrid ThetaEffectiveOddPrefix
open ThetaPrefixGridEvidence.ThetaLongHaul

def denom (m : ℕ) := 2*m+1
def signedPrefix (p : ℕ) : ℝ := (depthPrefixSum (depth p) p : ℝ)
def normalized (p : ℕ) : ℝ := signedPrefix p / p / log (log p)

theorem denom_top : Tendsto denom atTop atTop :=
  tendsto_atTop_mono (fun m => show m ≤ 2*m+1 by omega) tendsto_id

theorem absolute_comparison :
    Tendsto (fun m => signedPrefix (denom m)/(denom m : ℝ) - mean (depth (denom m))/2) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (ThetaMovingPrefixBudget.vanishes.comp denom_top)
  filter_upwards [(depth_top.comp denom_top).eventually_gt_atTop 0] with m ht
  let t := depth (denom m)
  have h := estimate (t^3) t m (by dsimp [t]; positivity)
  simpa only [Function.comp_apply,signedPrefix,denom,grid,ThetaMovingPrefixBudget.error,words,Real.norm_eq_abs,t] using h

theorem diagonal : Tendsto (fun m => normalized (denom m)) atTop (𝓝 (1/2 : ℝ)) := by
  have he := absolute_comparison.div_atTop (loglog_top.comp denom_top)
  have hm := (sharp_logarithm.comp (depth_top.comp denom_top)).mul (log_depth.comp denom_top)
  have h := he.add (hm.div_const 2)
  simp only [one_mul,zero_add] at h
  apply h.congr'
  filter_upwards [(depth_top.comp denom_top).eventually_gt_atTop 1] with m ht
  have hd : log (depth (denom m)) ≠ 0 := (log_pos (by exact_mod_cast ht)).ne'
  change (signedPrefix (denom m)/_ - mean (depth (denom m))/2)/_ +
    (mean (depth (denom m))/_ * (_/log (log (denom m))))/2 = normalized _
  unfold normalized
  simp only [Function.comp_apply]
  field_simp [hd]
  <;> ring

theorem along_odd {P : ℕ → Prop} (h : ∀ᶠ m : ℕ in atTop, P (denom m)) :
    ∀ᶠ p : ℕ in atTop, Odd p → P p := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (2*M+1)] with p hp
  rintro ⟨m,rfl⟩
  exact hM m (by omega)

theorem all_odd (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, Odd p → |normalized p - 1/2| < ε := by
  apply along_odd
  simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp diagonal ε hε

theorem lower (c : ℝ) (hc : c < 1/2) :
    ∀ᶠ p : ℕ in atTop, Odd p → c*(p : ℝ)*log (log p) < signedPrefix p := by
  have h := along_odd (P := fun p => c < normalized p) (diagonal.eventually (lt_mem_nhds hc))
  filter_upwards [h,loglog_top.eventually_gt_atTop 0,eventually_gt_atTop (0 : ℕ)] with p hp hl hpos ho
  have he := (lt_div_iff₀ hl).mp (hp ho)
  have hr := (lt_div_iff₀ (Nat.cast_pos.mpr hpos : 0 < (p : ℝ))).mp he
  linarith

#print axioms absolute_comparison
#print axioms diagonal
#print axioms all_odd
#print axioms lower

end Arxiv.«2501.03234».ThetaGrowingOddPrefix
```

### ThetaSingleDepthOvershoot

```lean
import ThetaGrowingOddPrefix

/-! Consequences for the pinned theta sum, conditional on overshoot at one prescribed depth. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaSingleDepthOvershoot
open ThetaGrowingOddPrefix ThetaExplicitPrefixDepth ThetaMovingPrefixBudget
open ThetaPrefixGridEvidence.ThetaLongHaul

def SingleDepth : Prop := ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime → Odd p →
  signedPrefix p ≤ (S p : ℝ)+C*(p : ℝ)

theorem of_H3 (h : OMA.R_Arxiv_2501_03234_conjecture_4_4_R1.H3) : SingleDepth := by
  obtain ⟨C,_,bound⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [eligible] with p hp hprime hodd
  simpa only [signedPrefix,depthPrefixSum,RealECF.ecfPrefix_eq_explicit_rec] using
    bound p hprime hodd (depth p) hp

private lemma absorb (C c d : ℝ) (hcd : c < d) :
    ∀ᶠ p : ℕ in atTop, c*(p : ℝ)*log (log p) + C*p < d*p*log (log p) := by
  filter_upwards [loglog_top.eventually_gt_atTop (C/(d-c)),eventually_gt_atTop (0 : ℕ)] with p hl hp
  have h := (div_lt_iff₀ (sub_pos.mpr hcd)).mp hl
  have he := mul_lt_mul_of_pos_left h (Nat.cast_pos.mpr hp : (0 : ℝ)<p)
  linarith only [he]

theorem obstruction (A c : ℝ) (hc : c < 1/2) :
    ∀ᶠ p : ℕ in atTop, Odd p → (S p : ℝ) ≤ A*p →
      c*p*log (log p) < signedPrefix p-(S p : ℝ) := by
  let d := (c+1/2)/2
  have hcd : c < d := by dsimp [d]; linarith
  have hd : d < 1/2 := by dsimp [d]; linarith
  filter_upwards [lower d hd,absorb A c d hcd] with p h₁ h₂ ho hs
  linarith [h₁ ho]

theorem original_lower (h : SingleDepth) (c : ℝ) (hc : c < 1/2) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Odd p → c*p*log (log p) < (S p : ℝ) := by
  obtain ⟨C,hC⟩ := h
  let d := (c+1/2)/2
  have hcd : c < d := by dsimp [d]; linarith
  have hd : d < 1/2 := by dsimp [d]; linarith
  filter_upwards [lower d hd,absorb C c d hcd,hC] with p h₁ h₂ h₃ hp ho
  linarith [h₁ ho,h₃ hp ho]

theorem root (h : SingleDepth) : type_of% @Arxiv.«2501.03234».conjecture_4_4 := by
  intro n
  filter_upwards [original_lower h (1/4) (by norm_num),
    loglog_top.eventually_gt_atTop (4*(n : ℝ)),eventually_gt_atTop (0 : ℕ)] with p hl hlog hp hprime hodd
  have he := mul_lt_mul_of_pos_left hlog (Nat.cast_pos.mpr hp : (0 : ℝ)<p)
  have hh : (n : ℝ)*p < (S p : ℝ) := by linarith [hl hprime hodd]
  exact_mod_cast hh

#print axioms of_H3
#print axioms obstruction
#print axioms original_lower
#print axioms root

end Arxiv.«2501.03234».ThetaSingleDepthOvershoot
```
