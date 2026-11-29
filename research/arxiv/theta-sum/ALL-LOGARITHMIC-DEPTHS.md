# Positive signed theta increments through an explicit superlogarithmic depth

Put \(x=\sqrt{\log p}\), let \(b=2\cdot 8^{3/4}\zeta(3/2)^2\) and \(k=144b+1\), and set
\[
 T(p)=\left\lfloor\frac{\log p\,\log\log p}{4k}\right\rfloor .
\]
For every sufficiently large odd denominator \(p\), every signed increment \(P_{n+1}(p)-P_n(p)\) with \(n<T(p)\) is positive. Uniformly for growing \(n<T(p)\), its value times \((n+1)/p\) tends to \(1/2\). The prefix itself satisfies
\[
 \frac{P_{T(p)}(p)}p-\tfrac12(\log\log p+\log\log\log p)
 \ \longrightarrow\ \frac{\gamma-\Delta-\log(4k)}2 .
\]
These are asymptotic statements with an explicit depth function. [Schedule and floor shift](ThetaSuperlogDepthSchedule.lean) · [Signed arithmetic transfer](#thetasuperlogoddprefix)

For every \(c>0\), all sufficiently large odd denominators \(p\) have strictly increasing signed even-continued-fraction prefixes \(P_0(p),\ldots,P_{\lfloor c\log p\rfloor}(p)\). The threshold for \(p\) may depend on \(c\). Consequently for every real \(d\), every sufficiently large odd \(p\) satisfies
\[
  P_{n+1}(p)\le P_n(p)\ \Longrightarrow\ n>d\log p
  \qquad\text{for every }n.
\]
This includes all sufficiently large primes \(p\equiv1\bmod8\). It concerns signed sums over the even numerators at the actual integer denominator. [Exact arithmetic prefix, OMA H2](https://github.com/lefttosolve2/open-math-agents/pull/28015) · [Explicit fixed-range comparison](POSITIVE-LOG-DEPTH.md)

For \(T=\lfloor c\log p\rfloor\), the normalized increment \((n+1)(P_{n+1}-P_n)/p\) tends to \(1/2\) uniformly for growing \(n<T\). Moreover
\[
 \frac{P_T(p)}p-\frac12\log\log p
   \longrightarrow \frac{\gamma-\Delta+\log c}{2}.
\]
Here \(\Delta\) is the previously computed convergent harmonic deficit. For each \(c>0\) there are constants \(\eta,D>0\) for which the grid error in \(P_T/p\) and in every scaled step before \(T\) is bounded by \(T(1/(2p)+D/p^\eta)\), relative to the corresponding real transfer quantities. [Definition of the constant](CENTERED-ECF-PREFIX.md) · [Power saving](ThetaArbitraryLogBudget.lean)

## The original sum

At this same depth \(T^2\le p\) eventually. A single upper bound \(P_T(p)\le S(p)+Cp\) for all sufficiently large odd primes would imply
\[
 S(p)/p>\tfrac12(\log\log p+\log\log\log p)+b_0
\]
eventually for every \(b_0<(\gamma-\Delta-\log(4k))/2-C\). The exact OMA H3 supplies this upper bound. Unconditionally, whenever \(S(p)/p-\tfrac12\log\log p\le A\), the normalized overshoot \((P_T(p)-S(p))/p\) exceeds \(\tfrac12\log\log\log p+b_0\) for every fixed \(b_0<(\gamma-\Delta-\log(4k))/2-A\) and all sufficiently large odd denominators. [Exact transfer and hypotheses](#thetareturndepthobstruction)

For every \(A,B\in\mathbb R\) there is a fixed \(c>0\) such that every sufficiently large odd denominator with \(S(p)/p-\tfrac12\log\log p\le A\) has an admissible depth \(T=\lfloor c\log p\rfloor\), \(T^2\le p\), at which \(P_T(p)-S(p)>Bp\).

Thus the exact OMA H3 hypothesis would imply \(S(p)/p-\tfrac12\log\log p\to+\infty\) along odd primes. The uniformity in the H3 constant is essential: choose \(c\) after fixing the desired excess and that constant. For every fixed \(c>0\), H3 is also equivalent to the eventual overshoot bound restricted to \(\lfloor c\log p\rfloor\le t\) and \(t^2\le p\). H3 itself and pointwise positivity of \(S(p)\) remain open. [Original H3](https://github.com/lefttosolve2/open-math-agents/pull/21388) · [Pinned DeepMind sum and root](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Original paper](https://arxiv.org/abs/2501.03234)

## Kernel replay

Independent Lean 4.33.1 replay checked 60 modules, including the 40 notebook sources, the pinned DeepMind source, three external OMA modules and sixteen exact prefix adapters. All 135 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Inducing on the neutral branch

Use the classical induced ECF map that skips a run of \(s\) neutral branches and the next nonneutral digit. Its invariant density is proportional to \((1+x)^{-1}+(3-x)^{-1}\). Cellarosi gives this induced map and density. We use \(\rho(x)=2/((1+x)(3-x))\). The kernel proof establishes its finite branch inequalities directly. [Cellarosi, §2, pp. 4–5](https://arxiv.org/pdf/0802.4459#page=5) · [Continued fractions and Hardy sums](https://doi.org/10.1007/s12188-024-00283-3) · [Finite density identities](ThetaInducedPrefixDensity.lean)

For a complete return branch \(B\), normalize its Jacobian as \(q_B(x)=|B'(x)|\rho(Bx)/\rho(x)\). Finite sums of these weights are at most one. The sum of their \(3/4\) powers is uniformly bounded. A fixed nonneutral digit has \(q_B(x)\ge1/(18(s+1)^2)\) for every run length \(s\). For each \(\varepsilon>0\), choose enough initial values of \(s\) that their harmonic sum dominates the bounded perturbation from replacing \(q_B\) by \(q_B^{1-\delta}\). A sufficiently small \(\delta>0\) then gives
\[
 \sum_B e^{-\varepsilon\delta(s+1)}q_B(x)^{1-\delta}\le1
\]
uniformly over finite truncations. A finite sum over remaining neutral runs transfers this bound to the raw digit cylinders. Their lengths \(L_w\) at depth \(t\) satisfy \(\sum_w L_w^{1-\delta}\le C_\varepsilon e^{\varepsilon\delta t}\), for a \(\delta\le1/4\) independent of the alphabet and depth. [Return tail](ThetaReturnTailBounds.lean) · [Discounted branches](ThetaDiscountedReturns.lean) · [Cylinder lengths](ThetaParabolicCylinderPressure.lean)

A left grid margin of width \(h\) in a cell of length \(L\) costs at most \(h^\delta L^{1-\delta}\). Taking \(\varepsilon=1/(2c)\) leaves a power saving at \(t\le c\log p\); the uniform step and prefix bounds then follow from the signed real transfer. The underlying induced density is classical. The claimed arithmetic statements concern the signed rational-grid prefixes of the named reduction. [Fractional margin inequality](ThetaFractionalGridMargin.lean) · [Earlier grid comparison](GROWING-DEPTH-PREFIX.md)

For the moving cutoff choose \(\delta=1/x\), \(\varepsilon=k/\log x\), and \(\lambda=\varepsilon\delta\). The first \(\lfloor x\rfloor\) return times have harmonic sum at least \(\log x\). For sufficiently large \(x\), this yields a moment bound \(4e^{\lambda n}/\lambda\). At \(n\le T(p)\), \(\lambda n\le x/2\) and \(p^{-\delta}=e^{-x}\). The grid margin is at most \(8x^2e^{-x/2}/k\), and this still tends to zero after multiplication by \(T(p)\). [Parameter certificate](ThetaSlowReturnParameters.lean) · [Finite margin and convergence](ThetaSuperlogGridBudget.lean)

## Exact source adapters

Use the immutable OMA parent and accepted H1/H2 inputs, the H2 namespace enclosure, and the adapters from the [real-prefix](SHARP-ECF-PREFIX.md), [growing-depth](GROWING-DEPTH-PREFIX.md), [centered-prefix](CENTERED-ECF-PREFIX.md) and [positive logarithmic-depth](POSITIVE-LOG-DEPTH.md) notes. Then compile the four modules below in order.

### ThetaAllLogDepths

```lean
import ThetaArbitraryLogBudget
import ThetaPositiveLogDepth

/-! Positive signed increments and centered prefix asymptotics at every fixed logarithmic scale. -/
noncomputable section
open Filter Topology Set Real
namespace Arxiv.«2501.03234».ThetaAllLogDepths
open ThetaArithmeticDepthIncrement ThetaLogarithmicDepthBudget ThetaArbitraryLogBudget
open ThetaFractionalOddGrid ThetaGrowingOddPrefix ThetaCenteredOddPrefix ThetaSharpOMAPrefix
open ThetaSharpPrefixMass ThetaPositiveLogDepth

theorem rates (c : ℝ) (hc : 0 < c) : ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
    ∀ m : ℕ, 1 < denom m →
      (|prefixValue (scale c (denom m)) (denom m)/(denom m : ℝ)-mean (scale c (denom m))/2| ≤
        (scale c (denom m) : ℝ)*price D η (denom m)) ∧
      ∀ n < scale c (denom m), |((n : ℝ)+1)*(step n (denom m)/(denom m : ℝ)-mass n/2)| ≤
        (scale c (denom m) : ℝ)*price D η (denom m) := by
  obtain ⟨η,D,hη,hD,h⟩ := choose c hc
  refine ⟨η,D,hη,hD,?_⟩
  intro m hp
  let p := denom m
  let T := scale c p
  constructor
  · obtain ⟨δ,V,hd,hs,hm,he⟩ := h p hp T le_rfl
    apply (prefix_error_of T m hd hs hm).trans
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (Nat.cast_nonneg _)
  · intro n hn
    obtain ⟨δ,V,hd,hs,hm,he⟩ := h p hp (n+1) hn
    have hh := (increment_error_of n m hd hs hm).trans (add_le_add le_rfl he)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1)]
    exact mul_le_mul (by exact_mod_cast hn : (n : ℝ)+1 ≤ (T : ℝ)) hh (abs_nonneg _) (Nat.cast_nonneg _)

theorem tracking (c : ℝ) (hc : 0 < c) : Tracking c := by
  obtain ⟨η,D,hη,hD,h⟩ := rates c hc
  intro ε hε
  apply along_odd
  filter_upwards [(ThetaArbitraryLogBudget.vanishes hc hD hη |>.comp denom_top).eventually_lt_const hε,
    denom_top.eventually_gt_atTop 1] with m he hp
  exact fun n hn => ((h m hp).2 n hn).trans_lt he

theorem monotonicity (c : ℝ) (hc : 0 < c) :
    ∀ᶠ p : ℕ in atTop, Odd p → StrictMonoOn (fun n => prefixValue n p) (Iic (scale c p)) :=
  strictly_increasing_of (tracking c hc)

theorem harmonic (c : ℝ) (hc : 0 < c) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ p : ℕ in atTop, Odd p → ∀ n ≥ N, n < scale c p →
      |((n : ℝ)+1)*(step n p/(p : ℝ))-1/2| < ε := harmonic_steps_of (tracking c hc) ε hε

theorem centered (c : ℝ) (hc : 0 < c) :
    Tendsto (fun m => prefixValue (scale c (denom m)) (denom m)/(denom m : ℝ) -
      log (log (denom m))/2) atTop (𝓝 ((offset+log c)/2)) := by
  apply centered_of hc
  obtain ⟨η,D,hη,hD,h⟩ := rates c hc
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ((ThetaArbitraryLogBudget.vanishes hc hD hη).comp denom_top)
  filter_upwards [denom_top.eventually_gt_atTop 1] with m hp
  exact (h m hp).1

#print axioms rates
#print axioms monotonicity
#print axioms harmonic
#print axioms centered
end Arxiv.«2501.03234».ThetaAllLogDepths
```

### ThetaSuperlogObstruction

```lean
import ThetaAllLogDepths
import ThetaLateDepthOvershoot

/-! First possible negative depth and the pointwise excess required by the exact H3 overshoot. -/
noncomputable section
open Filter Topology Set Real
namespace Arxiv.«2501.03234».ThetaSuperlogObstruction
open ThetaLogarithmicDepthBudget ThetaFractionalOddGrid ThetaArithmeticDepthIncrement
open ThetaGrowingOddPrefix ThetaCenteredOddPrefix ThetaAllLogDepths ThetaLateDepthOvershoot
open ThetaPrefixGridEvidence.ThetaLongHaul

theorem first_nonpositive (d : ℝ) :
    ∀ᶠ p : ℕ in atTop, Odd p → ∀ n : ℕ, step n p ≤ 0 → d*log p < (n : ℝ) := by
  let c := max d 0+1
  have hc : 0 < c := by dsimp [c]; linarith [le_max_right d 0]
  filter_upwards [monotonicity c hc,log_top.eventually_gt_atTop 1] with p h hl ho n hs
  have he : scale c p ≤ n := by
    by_contra! hn
    have inc := h ho (show n ∈ Iic (scale c p) from hn.le) (show n+1 ∈ Iic (scale c p) from hn) (Nat.lt_succ_self n)
    simp only [step,Int.cast_sub] at hs
    change (depthPrefixSum n p : ℝ) < (depthPrefixSum (n+1) p : ℝ) at inc
    linarith only [inc,hs]
  have hf : c*log p < (scale c p : ℝ)+1 := Nat.lt_floor_add_one _
  have hn : (scale c p : ℝ) ≤ n := by exact_mod_cast he
  have hd := mul_le_mul_of_nonneg_right (le_max_left d 0) (zero_lt_one.trans hl).le
  dsimp [c] at hf
  linarith only [hn,hf,hd,hl]

theorem late_equivalence (c : ℝ) (hc : 0 < c) :
    OMA.R_Arxiv_2501_03234_conjecture_4_4_R1.H3 ↔ Late c :=
  exact_H3_of hc (monotonicity c hc)

lemma large_prefix (b : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℕ in atTop, Odd p →
    b < prefixValue (scale c p) p/p - log (log p)/2 := by
  let c := exp (2*(b+1)-offset)
  have hc : 0 < c := exp_pos _
  have hb : b < (offset+log c)/2 := by dsimp [c]; rw [log_exp]; linarith
  exact ⟨c,hc,along_odd ((ThetaAllLogDepths.centered c hc).eventually (lt_mem_nhds hb))⟩

theorem obstruction (A B : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℕ in atTop, Odd p →
    (S p : ℝ)/p-log (log p)/2 ≤ A → scale c p*scale c p ≤ p ∧
      B*p < prefixValue (scale c p) p-(S p : ℝ) := by
  obtain ⟨c,hc,h⟩ := large_prefix (A+B)
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eligible hc,eventually_gt_atTop (0 : ℕ)] with p he hl hp ho hs
  refine ⟨hl,?_⟩
  have hh : B < (prefixValue (scale c p) p-(S p : ℝ))/p := by rw [sub_div]; linarith only [he ho,hs]
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hp : (0 : ℝ)<p)).mp hh

theorem original_excess (h : OMA.R_Arxiv_2501_03234_conjecture_4_4_R1.H3) (b : ℝ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Odd p → b < (S p : ℝ)/p - log (log p)/2 := by
  obtain ⟨C,_,hC⟩ := h
  obtain ⟨c,hc,H⟩ := large_prefix (b+C)
  filter_upwards [H,eligible hc,eventually_gt_atTop (0 : ℕ)] with p hg he hp hprime ho
  have hpos : (0 : ℝ)<p := Nat.cast_pos.mpr hp
  have hh : prefixValue (scale c p) p ≤ (S p : ℝ)+C*p := by
    simpa only [prefixValue,depthPrefixSum,RealECF.ecfPrefix_eq_explicit_rec] using hC p hprime ho (scale c p) he
  have hb : prefixValue (scale c p) p/p ≤ (S p : ℝ)/p+C := by
    rw [div_le_iff₀ hpos,add_mul,div_mul_cancel₀ _ hpos.ne']
    exact hh
  linarith only [hg ho,hb]

#print axioms first_nonpositive
#print axioms late_equivalence
#print axioms obstruction
#print axioms original_excess
end Arxiv.«2501.03234».ThetaSuperlogObstruction
```

### ThetaSuperlogOddPrefix

```lean
import ThetaSuperlogDepthSchedule
import ThetaPositiveLogDepth

/-! Simultaneous signed increments and the arithmetic prefix at the return cutoff. -/
noncomputable section
open Filter Topology Set Real
namespace Arxiv.«2501.03234».ThetaSuperlogOddPrefix
open ThetaSlowReturnParameters ThetaSuperlogGridBudget ThetaSuperlogDepthSchedule
open ThetaLogarithmicDepthBudget ThetaFractionalOddGrid ThetaArithmeticDepthIncrement
open ThetaGrowingOddPrefix ThetaCenteredOddPrefix ThetaSharpOMAPrefix ThetaSharpPrefixMass

def error (p : ℕ) : ℝ := (limitDepth (parameter p) : ℝ)*width (parameter p)

theorem error_zero : Tendsto error atTop (𝓝 0) := small_error.comp parameter_top

theorem rates : ∀ᶠ m : ℕ in atTop,
    |prefixValue (depth (denom m)) (denom m)/(denom m : ℝ)-mean (depth (denom m))/2| ≤ error (denom m) ∧
    ∀ n < depth (denom m), |((n : ℝ)+1)*(step n (denom m)/(denom m : ℝ)-mass n/2)| ≤ error (denom m) := by
  filter_upwards [denom_top.eventually_gt_atTop 1,(parameter_top.comp denom_top).eventually_ge_atTop 4,
    ((tendsto_log_atTop.comp parameter_top).comp denom_top).eventually_ge_atTop cost] with m hp hx hl
  let x := parameter (denom m)
  have hx' : 4 ≤ x := hx
  have hl' : cost ≤ log x := hl
  obtain ⟨he,hd⟩ := parameter_eq hp
  change exp (x^2) = (denom m : ℝ) at he
  change limitDepth x = depth (denom m) at hd
  have hpos : 0 < x := by linarith
  have hδ : 0 ≤ deficit x := inv_nonneg.mpr hpos.le
  have hδ' : deficit x ≤ 1 := (inv_le_one₀ hpos).mpr (by linarith)
  have hwidth {V : ℝ} (hV : (2/exp (x^2))^(deficit x)*V ≤ margin x) :
      1/(2*(denom m : ℝ))+(2/(denom m : ℝ))^(deficit x)*V ≤ width x := by
    unfold width
    rw [← he]
    exact add_le_add le_rfl hV
  constructor
  · obtain ⟨V,hm,hV⟩ := effective hx' hl' (limitDepth x) le_rfl
    rw [← hd]
    exact (prefix_error_of _ m hδ hδ' hm).trans (mul_le_mul_of_nonneg_left (hwidth hV) (Nat.cast_nonneg _))
  · intro n hn
    rw [← hd] at hn
    obtain ⟨V,hm,hV⟩ := effective hx' hl' (n+1) hn
    have hh := (increment_error_of n m hδ hδ' hm).trans (hwidth hV)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1)]
    exact mul_le_mul (by exact_mod_cast hn : (n : ℝ)+1 ≤ (limitDepth x : ℝ)) hh (abs_nonneg _) (Nat.cast_nonneg _)

theorem tracking (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p : ℕ in atTop, Odd p → ∀ n < depth p,
    |((n : ℝ)+1)*(step n p/(p : ℝ)-mass n/2)| < ε := by
  apply along_odd
  filter_upwards [rates,(error_zero.comp denom_top).eventually_lt_const hε] with m he hh
  exact fun n hn => (he.2 n hn).trans_lt hh

theorem centered : Tendsto (fun m => prefixValue (depth (denom m)) (denom m)/(denom m : ℝ) -
    (log (log (denom m))+log (log (log (denom m))))/2) atTop (𝓝 ((offset-log (4*cost))/2)) := by
  have h₁ : Tendsto (fun m => prefixValue (depth (denom m)) (denom m)/(denom m : ℝ) -
      mean (depth (denom m))/2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (rates.mono fun _ h => h.1) (error_zero.comp denom_top)
  have h₂ := real_mean.comp (depth_top.comp denom_top)
  have h₃ := shift.comp denom_top
  have h := h₁.add ((h₂.add h₃).div_const 2)
  rw [zero_add,← sub_eq_add_neg] at h
  apply h.congr
  intro m
  simp only [Function.comp_apply]
  ring

#print axioms tracking
#print axioms centered
end Arxiv.«2501.03234».ThetaSuperlogOddPrefix
```

### ThetaReturnDepthObstruction

```lean
import ThetaSuperlogOddPrefix
import ThetaLateDepthOvershoot

/-! Pointwise theta consequences of the explicit superlogarithmic return cutoff. -/
noncomputable section
open Filter Topology Set Real
namespace Arxiv.«2501.03234».ThetaReturnDepthObstruction
open ThetaSlowReturnParameters ThetaSuperlogDepthSchedule ThetaSuperlogOddPrefix
open ThetaFractionalOddGrid ThetaArithmeticDepthIncrement ThetaGrowingOddPrefix ThetaCenteredOddPrefix
open ThetaSharpPrefixMass ThetaPrefixGridEvidence.ThetaLongHaul

def center (p : ℕ) : ℝ := (log (log p)+log (log (log p)))/2

theorem positive_steps : ∃ a : ℝ, 0 < a ∧ ∀ᶠ p : ℕ in atTop, Odd p →
    ∀ n < depth p, a*(p : ℝ) < ((n : ℝ)+1)*step n p := by
  obtain ⟨a,ha,hm⟩ := ThetaPositivePrefixMass.harmonic_lower
  refine ⟨a/4,by positivity,?_⟩
  filter_upwards [tracking (a/4) (by positivity),eventually_gt_atTop (0 : ℕ)] with p ht hp ho n hn
  have hs := (abs_lt.mp (ht ho n hn)).1
  have h : a/4 < (((n : ℝ)+1)*step n p)/(p : ℝ) := by
    rw [mul_div_assoc]
    linarith only [hs,hm n]
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hp : (0 : ℝ)<p)).mp h

theorem first_nonpositive : ∀ᶠ p : ℕ in atTop, Odd p → ∀ n, step n p ≤ 0 → depth p ≤ n := by
  obtain ⟨a,ha,h⟩ := positive_steps
  filter_upwards [h] with p he ho n hn
  by_contra! hlt
  have hnon := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (n : ℝ)+1) hn
  linarith only [hnon,he ho n hlt,mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) p)]

theorem harmonic (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ p : ℕ in atTop, Odd p → ∀ n ≥ N, n < depth p →
      |((n : ℝ)+1)*(step n p/(p : ℝ))-1/2| < ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp one_step ε hε)
  refine ⟨N,?_⟩
  filter_upwards [tracking (ε/2) (by positivity)] with p h ho n hn hs
  have h₁ := abs_lt.mp (h ho n hs)
  have h₂ := abs_lt.mp (show |((n : ℝ)+1)*mass n-1| < ε by simpa only [Real.dist_eq] using hN n hn)
  rw [abs_lt]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem forced_overshoot (A b : ℝ) (hb : b < (offset-log (4*cost))/2-A) :
    ∀ᶠ p : ℕ in atTop, Odd p → (S p : ℝ)/p-log (log p)/2 ≤ A →
      depth p*depth p ≤ p ∧ log (log (log p))/2+b < (prefixValue (depth p) p-(S p : ℝ))/p := by
  have h := along_odd (P := fun p => A+b < prefixValue (depth p) p/p-center p)
    (centered.eventually (lt_mem_nhds (show A+b < (offset-log (4*cost))/2 by linarith)))
  filter_upwards [h,eligible] with p hh he ho hs
  refine ⟨he,?_⟩
  rw [sub_div]
  have hp := hh ho
  unfold center at hp
  linarith only [hp,hs]

theorem original_of_overshoot (C b : ℝ) (hb : b < (offset-log (4*cost))/2-C)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → Odd p → prefixValue (depth p) p ≤ (S p : ℝ)+C*p) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Odd p → center p+b < (S p : ℝ)/p := by
  have hlim := along_odd (P := fun p => b+C < prefixValue (depth p) p/p-center p)
    (centered.eventually (lt_mem_nhds (show b+C < (offset-log (4*cost))/2 by linarith)))
  filter_upwards [h,hlim,eventually_gt_atTop (0 : ℕ)] with p hm he hp hprime ho
  have hpos : (0 : ℝ)<p := Nat.cast_pos.mpr hp
  have hh : prefixValue (depth p) p/p ≤ (S p : ℝ)/p+C := by
    rw [div_le_iff₀ hpos,add_mul,div_mul_cancel₀ _ hpos.ne']
    exact hm hprime ho
  linarith only [hh,he ho]

theorem original_of_H3 (h : OMA.R_Arxiv_2501_03234_conjecture_4_4_R1.H3) : ∃ b : ℝ,
    ∀ᶠ p : ℕ in atTop, p.Prime → Odd p → center p+b < (S p : ℝ)/p := by
  obtain ⟨C,_,hC⟩ := h
  refine ⟨(offset-log (4*cost))/2-C-1,original_of_overshoot C _ (by linarith) ?_⟩
  filter_upwards [eligible] with p he hp ho
  simpa only [prefixValue,depthPrefixSum,RealECF.ecfPrefix_eq_explicit_rec] using hC p hp ho (depth p) he

#print axioms positive_steps
#print axioms first_nonpositive
#print axioms harmonic
#print axioms forced_overshoot
#print axioms original_of_overshoot
#print axioms original_of_H3
end Arxiv.«2501.03234».ThetaReturnDepthObstruction
```
