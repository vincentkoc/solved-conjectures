# Positive theta prefix increments through logarithmic depth

Let \(P_n(p)\) denote the OMA signed even-continued-fraction prefix at depth \(n\), summed over the even numerators of an odd denominator \(p\). Put \(D=2\sum_{j\ge1}j^{-3/2}=2\zeta(3/2)\). Fix \(c>0\) with \(c\log D<1/4\), and put \(T(p)=\lfloor c\log p\rfloor\). The choice \(c=1/(8\log D)\) is admissible.

For all sufficiently large odd denominators, \(P_0(p),P_1(p),\ldots,P_{T(p)}(p)\) is strictly increasing. There is an \(a>0\) such that every increment before \(T(p)\) exceeds \(ap/(n+1)\). More precisely, for every \(\varepsilon>0\) there is an \(N\) such that, for every sufficiently large odd \(p\) and every \(N\le n<T(p)\),
\[
 \left|\frac{(n+1)(P_{n+1}(p)-P_n(p))}{p}-\frac12\right|<\varepsilon.
\]
This includes each sufficiently large prime congruent to one modulo eight. Small denominators can have negative individual increments. The signed terminal sum is still subject to cancellation beyond the cutoff. [OMA arithmetic prefix](https://github.com/lefttosolve2/open-math-agents/pull/28015) · [Previous centered comparison](CENTERED-ECF-PREFIX.md) · [Continued fractions and Hardy sums](https://doi.org/10.1007/s12188-024-00283-3)

## The remaining overshoot

The exact OMA H3 hypothesis is equivalent to the following late-depth statement. For some \(C\ge0\), every sufficiently large odd prime satisfies \(P_t(p)\le S(p)+Cp\) at **every** integer depth \(T(p)\le t\) with \(t^2\le p\). The forward implication is a restriction. Conversely, \(T(p)^2\le p\) eventually, so monotonicity bounds every earlier prefix by the value at the first late depth. A finite maximum argument absorbs all remaining small primes into the constant. [Exact H3 and parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/21388) · [Pinned original sum](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Berndt, Bhat, Meyer, Xie and Zaharescu](https://arxiv.org/abs/2501.03234)

Unconditionally on every odd grid,
\[
 \frac{P_{T(p)}(p)}p-\frac12\log\log p
 \longrightarrow \frac{\gamma-\Delta+\log c}{2},
\]
where \(\Delta\) is the summable harmonic deficit from the centered comparison. A bound \(P_{T(p)}(p)\le S(p)+Cp\) at this one depth alone therefore gives \(S(p)/p>\tfrac12\log\log p+b\) eventually on odd primes for every \(b<(\gamma-\Delta+\log c)/2-C\). The single-depth and late-depth overshoot estimates both remain open. [Harmonic deficit](CENTERED-ECF-PREFIX.md) · [Related DeepMind row reduction](https://github.com/google-deepmind/formal-conjectures/pull/7589)

## Kernel replay

Independent Lean 4.33.1 replay checked 42 modules, including the 26 notebook sources, the pinned DeepMind source, three external OMA modules and twelve exact prefix adapters. All 92 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## The grid estimate

If a cylinder has length \(L\), a left boundary margin of width \(h\) costs at most \(\min(h,L)\le h^{1/4}L^{3/4}\). Each branch indexed by \(i\ge0\) contracts interval length by at most \((i+1)^{-2}\), and each index has two orientations. Thus the sum of the \(3/4\) powers of the cylinder lengths is at most \(D^t\) at depth \(t\), uniformly over finite digit alphabets. Sending the alphabet cutoff to infinity removes its uncovered-length term. The resulting bound for an observable of amplitude \(A\) on the even grid is \(A[1/(2p)+(2/p)^{1/4}D^t]\), including the exact endpoint contribution. [Cylinder moment](ThetaPrefixCylinderMoment.lean) · [Fractional margin](ThetaFractionalGridMargin.lean) · [Logarithmic budget](ThetaLogarithmicDepthBudget.lean)

The difference of consecutive real prefixes has amplitude one and is constant on each cylinder at depth \(n+1\). Its integral is the signed transfer mass \(m_n\). Each \(m_n\) is positive because the first pair of interlacing branches has strictly positive difference on the open interval. The earlier limit \((n+1)m_n\to1\) gives a uniform positive lower bound after multiplication by \(n+1\). Multiplying the grid error by \(n+1\le T\) costs \(o(1)\) uniformly. Applying the same bound to the prefix itself and using the centered real mean proves the displayed limit. [Positive transfer mass](ThetaPositivePrefixMass.lean) · [Sharp transfer estimate](SHARP-ECF-PREFIX.md) · [Underlying even-CF dynamics](https://arxiv.org/abs/0802.4459)

## Exact source adapters

Use the immutable OMA inputs and the H2 namespace enclosure documented in the [real-prefix note](SHARP-ECF-PREFIX.md). Compile the adapters from that note, the [growing-depth note](GROWING-DEPTH-PREFIX.md), and the [centered-prefix note](CENTERED-ECF-PREFIX.md) before the four modules below. The final equivalence uses the installed H3 recursor and the canonical \(S\).

### ThetaArithmeticDepthIncrement

```lean
import ThetaGrowingOddPrefix

/-! Finite odd-grid estimate for a single signed increment of the OMA prefix. -/
noncomputable section
open Set MeasureTheory Filter
namespace Arxiv.«2501.03234».ThetaArithmeticDepthIncrement
open ThetaPrefixGridEvidence.ThetaLongHaul ThetaPrefixGridEvidence.ThetaLongHaul.RealECF
open ThetaPrefixDigitCells ThetaPrefixWordMass ThetaPrefixAlphabetLoss
open ThetaSharpOMAPrefix ThetaSharpPrefixMass ThetaGrowingOddPrefix ThetaEffectiveOddPrefix

def changeAt (n : ℕ) (x : ℝ) := realPrefix (n+1) x-realPrefix n x
def step (n p : ℕ) : ℝ := ((depthPrefixSum (n+1) p-depthPrefixSum n p : ℤ) : ℝ)

theorem unit_change (n : ℕ) (x : ℝ) : |changeAt n x| ≤ 1 := by
  induction n generalizing x with
  | zero =>
    simpa only [changeAt,realPrefix,sub_zero,Nat.cast_one] using prefix_abs_le 1 x
  | succ n ih =>
    by_cases hx : x = 0
    · simp [changeAt,realPrefix,hx]
    by_cases hr : residue x < 1
    · have h := ih (residue x)
      simp only [changeAt] at h ⊢
      simp only [realPrefix,if_neg hx,if_pos hr,sub_sub_sub_cancel_left]
      rw [abs_sub_comm]
      simpa only [realPrefix] using h
    · have h := ih (2-residue x)
      simp only [changeAt] at h ⊢
      simp only [realPrefix,if_neg hx,if_neg hr,add_sub_add_left_eq_sub]
      simpa only [realPrefix] using h

lemma constant_change {K n : ℕ} (w : Word K (n+1)) {x y : ℝ}
    (hx : x ∈ (cell w).inside) (hy : y ∈ (cell w).inside) : changeAt n x = changeAt n y := by
  induction n generalizing x y with
  | zero =>
    have ha := (Cell.unit hx).1.ne'
    have hb := (Cell.unit hy).1.ne'
    simp [changeAt,realPrefix,ha,hb]
  | succ n ih =>
    rcases w with ⟨v,⟨i,b⟩⟩
    obtain ⟨a,ha,rfl⟩ := (represents _ _).mp hx
    obtain ⟨c,hc,rfl⟩ := (represents _ _).mp hy
    have h := ih v ha hc
    simp only [changeAt] at h ⊢
    cases b
    · simp only [point,Bool.false_eq_true,if_false,ThetaPrefixCellIntegral.dec,
        prefix_plus (n+1) i.val a (Cell.unit ha),prefix_plus n i.val a (Cell.unit ha),
        prefix_plus (n+1) i.val c (Cell.unit hc),prefix_plus n i.val c (Cell.unit hc)]
      linarith only [h]
    · simp only [point,if_true,ThetaPrefixCellIntegral.inc,
        prefix_minus (n+1) i.val a (Cell.unit ha),prefix_minus n i.val a (Cell.unit ha),
        prefix_minus (n+1) i.val c (Cell.unit hc),prefix_minus n i.val c (Cell.unit hc)]
      linarith only [h]

lemma mean_change (n : ℕ) : (∫ x in (0 : ℝ)..1, changeAt n x) = ThetaSharpPrefixMass.mass n := by
  unfold changeAt
  rw [intervalIntegral.integral_sub (prefix_intervalIntegrable (n+1) 0 1) (prefix_intervalIntegrable n 0 1)]
  simpa only [mean,realPrefix_eq_explicit_rec,ThetaLongHaul.RealECF.realPrefix_eq_explicit_rec] using increment n

theorem grid_identity (n m : ℕ) : (∫ x in (0 : ℝ)..1, changeAt n (evenGrid (denom m) x)) =
      (2/(denom m : ℝ))*step n (denom m)-1/(denom m : ℝ)*changeAt n (evenCell (denom m) m) := by
  let p := denom m
  change (∫ x in (0 : ℝ)..1, changeAt n (evenGrid p x)) = (2/(p : ℝ))*step n p-1/p*changeAt n (evenCell p m)
  unfold changeAt step
  rw [intervalIntegral.integral_sub (grid_prefix_intervalIntegrable (n+1) p 0 1) (grid_prefix_intervalIntegrable n p 0 1)]
  simp only [p,denom,grid_integral_eq_discrete,Int.cast_sub]
  ring

#print axioms unit_change
#print axioms grid_identity
end Arxiv.«2501.03234».ThetaArithmeticDepthIncrement
```

### ThetaFractionalOddGrid

```lean
import ThetaArithmeticDepthIncrement
import ThetaFractionalGridMargin
import ThetaLogarithmicDepthBudget

/-! Simultaneous bounds for the exact odd grid prefix and its signed increment. -/
noncomputable section
open Filter Topology Set MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaFractionalOddGrid
open ThetaArithmeticDepthIncrement ThetaSharpPrefixMass ThetaSharpOMAPrefix ThetaGrowingOddPrefix
open ThetaPrefixGridEvidence.ThetaLongHaul ThetaPrefixGridEvidence.ThetaLongHaul.RealECF
open ThetaEffectiveOddPrefix ThetaPrefixCylinderMoment ThetaLogarithmicDepthBudget

lemma discrete {p X M Z A B : ℝ} (hp : 0 < p) (hZ : |Z| ≤ A)
    (hq : |2/p*X-1/p*Z-M| ≤ 2*A*B) :
    |X/p-M/2| ≤ A*(1/(2*p)+B) := by
  have hz := abs_le.mp hZ
  have hq' := abs_le.mp hq
  have hl := mul_le_mul_of_nonneg_left hz.1 (show 0 ≤ 1/p by positivity)
  have hu := mul_le_mul_of_nonneg_left hz.2 (show 0 ≤ 1/p by positivity)
  rw [abs_le,show 1/(2*p)=(1/p)/2 by ring]
  simp only [div_eq_mul_inv] at hq' hl hu ⊢
  constructor <;> linarith only [hq'.1,hq'.2,hl,hu]

def prefixValue (t p : ℕ) : ℝ := (depthPrefixSum t p : ℝ)

theorem prefix_error_of (n m : ℕ) {δ V : ℝ} (hδ : 0 ≤ δ) (hs : δ ≤ 1)
    (hm : ∀ K : ℕ, (∑ w : ThetaPrefixWordMass.Word K n, (len (ThetaPrefixWordMass.cell w))^(1-δ)) ≤ V) : |prefixValue n (denom m)/(denom m : ℝ)-mean n/2| ≤
    (n : ℝ)*(1/(2*(denom m : ℝ))+(2/(denom m : ℝ))^δ*V) := by
  let p := denom m
  have hp : 0 < p := by simp [p,denom]
  have hpos : (0 : ℝ)<p := Nat.cast_pos.mpr hp
  have h := ThetaFractionalGridMargin.quadrature_of_moment (t := n) (A := (n : ℝ)) (h := 2/(p : ℝ)) hδ hs hm
    (Nat.cast_nonneg _) (by positivity) (prefix_abs_le n)
    (fun _ w => fun {x y} hx hy => constant_prefix w hx hy)
    (Q := evenGrid p) (fun _ hx => grid_round hp hx) (prefix_intervalIntegrable n 0 1)
    (grid_prefix_intervalIntegrable n p 0 1)
  have hmean : (∫ x in (0 : ℝ)..1, realPrefix n x) = mean n := by
    simp only [mean,realPrefix_eq_explicit_rec,ThetaLongHaul.RealECF.realPrefix_eq_explicit_rec]
  rw [hmean] at h
  change |(∫ x in (0 : ℝ)..1, realPrefix n (evenGrid (2*m+1) x))-_| ≤ _ at h
  rw [grid_integral_eq_discrete] at h
  simpa only [prefixValue,p,denom] using discrete hpos (prefix_abs_le n (evenCell p m)) h

theorem prefix_error (n m : ℕ) : |prefixValue n (denom m)/(denom m : ℝ)-mean n/2| ≤
    (n : ℝ)*gap (denom m) n := by
  apply prefix_error_of (δ := 1/4) (V := factor^n) n m (by norm_num) (by norm_num)
  intro K
  convert moment K n using 1 <;> norm_num

theorem increment_error_of (n m : ℕ) {δ V : ℝ} (hδ : 0 ≤ δ) (hs : δ ≤ 1)
    (hm : ∀ K : ℕ, (∑ w : ThetaPrefixWordMass.Word K (n+1), (len (ThetaPrefixWordMass.cell w))^(1-δ)) ≤ V) :
    |step n (denom m)/(denom m : ℝ)-mass n/2| ≤ (1/(2*(denom m : ℝ))+(2/(denom m : ℝ))^δ*V) := by
  let p := denom m
  have hp : 0 < p := by simp [p,denom]
  have hpos : (0 : ℝ)<p := Nat.cast_pos.mpr hp
  have h := ThetaFractionalGridMargin.quadrature_of_moment (t := n+1) (A := (1 : ℝ)) (h := 2/(p : ℝ)) hδ hs hm
    zero_le_one (by positivity) (unit_change n)
    (fun _ w => fun {x y} hx hy => constant_change w hx hy)
    (Q := evenGrid p) (fun _ hx => grid_round hp hx)
    ((prefix_intervalIntegrable (n+1) 0 1).sub (prefix_intervalIntegrable n 0 1))
    ((grid_prefix_intervalIntegrable (n+1) p 0 1).sub (grid_prefix_intervalIntegrable n p 0 1))
  rw [mean_change] at h
  change |(∫ x in (0 : ℝ)..1, changeAt n (evenGrid (denom m) x))-_| ≤ _ at h
  rw [grid_identity] at h
  simpa only [one_mul,p] using discrete hpos (unit_change n (evenCell p m)) h

theorem increment_error (n m : ℕ) :
    |step n (denom m)/(denom m : ℝ)-mass n/2| ≤ gap (denom m) (n+1) := by
  apply increment_error_of (δ := 1/4) (V := factor^(n+1)) n m (by norm_num) (by norm_num)
  intro K
  convert moment K (n+1) using 1 <;> norm_num

theorem uniform_error (c : ℝ) (n m : ℕ) (hn : n < scale c (denom m)) :
    |((n : ℝ)+1)*(step n (denom m)/(denom m : ℝ)-mass n/2)| ≤ error c (denom m) := by
  let p := denom m
  have hf : 1 ≤ factor := by linarith [factor_ge]
  have hg : gap p (n+1) ≤ gap p (scale c p) := by
    unfold gap
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hf hn) (by positivity)
  have hh := (increment_error n m).trans hg
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1)]
  exact mul_le_mul (by exact_mod_cast hn : (n : ℝ)+1 ≤ (scale c p : ℝ)) hh (abs_nonneg _) (Nat.cast_nonneg _)

#print axioms prefix_error
#print axioms increment_error
#print axioms uniform_error
end Arxiv.«2501.03234».ThetaFractionalOddGrid
```

### ThetaPositiveLogDepth

```lean
import ThetaFractionalOddGrid
import ThetaPositivePrefixMass
import ThetaCenteredOddPrefix

/-! Positive individual depth increments and the centered prefix at logarithmic depth. -/
noncomputable section
open Filter Topology Set Real
namespace Arxiv.«2501.03234».ThetaPositiveLogDepth
open ThetaFractionalOddGrid ThetaArithmeticDepthIncrement ThetaLogarithmicDepthBudget
open ThetaSharpPrefixMass ThetaGrowingOddPrefix ThetaCenteredOddPrefix ThetaSharpOMAPrefix

def Tracking (c : ℝ) : Prop := ∀ ε : ℝ, 0 < ε →
    ∀ᶠ p : ℕ in atTop, Odd p → ∀ n < scale c p,
      |((n : ℝ)+1)*(step n p/(p : ℝ)-mass n/2)| < ε

theorem uniform {c : ℝ} (hc : Admissible c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, Odd p → ∀ n < scale c p,
      |((n : ℝ)+1)*(step n p/(p : ℝ)-mass n/2)| < ε := by
  apply along_odd
  filter_upwards [(vanishes hc |>.comp denom_top).eventually_lt_const hε] with m h
  exact fun n hn => (uniform_error c n m hn).trans_lt h

theorem positive_steps_of {c : ℝ} (hc : Tracking c) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ p : ℕ in atTop, Odd p → ∀ n < scale c p,
      a*(p : ℝ) < ((n : ℝ)+1)*step n p := by
  obtain ⟨a,ha,hm⟩ := ThetaPositivePrefixMass.harmonic_lower
  refine ⟨a/4,by positivity,?_⟩
  filter_upwards [hc (a/4) (by positivity),eventually_gt_atTop (0 : ℕ)] with p h hp ho n hn
  have he := (abs_lt.mp (h ho n hn)).1
  have hh : a/4 < (((n : ℝ)+1)*step n p)/(p : ℝ) := by
    rw [mul_div_assoc]
    linarith only [he,hm n]
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hp : (0 : ℝ)<p)).mp hh

theorem positive_steps {c : ℝ} (hc : Admissible c) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ p : ℕ in atTop, Odd p → ∀ n < scale c p,
      a*(p : ℝ) < ((n : ℝ)+1)*step n p :=
  positive_steps_of (uniform hc)

theorem strictly_increasing_of {c : ℝ} (hc : Tracking c) :
    ∀ᶠ p : ℕ in atTop, Odd p → StrictMonoOn (fun n => prefixValue n p) (Iic (scale c p)) := by
  obtain ⟨a,ha,h⟩ := positive_steps_of hc
  filter_upwards [h] with p he ho
  apply strictMonoOn_Iic_of_lt_succ
  intro n hn
  have h₀ := (mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) p)).trans_lt (he ho n hn)
  have hpos := pos_of_mul_pos_right h₀ (by positivity)
  change prefixValue n p < prefixValue (n+1) p
  simpa only [step,Int.cast_sub,sub_pos,prefixValue] using hpos

theorem strictly_increasing {c : ℝ} (hc : Admissible c) :
    ∀ᶠ p : ℕ in atTop, Odd p → StrictMonoOn (fun n => prefixValue n p) (Iic (scale c p)) :=
  strictly_increasing_of (uniform hc)

theorem harmonic_steps_of {c : ℝ} (hc : Tracking c) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ p : ℕ in atTop, Odd p → ∀ n ≥ N, n < scale c p →
      |((n : ℝ)+1)*(step n p/(p : ℝ))-1/2| < ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp one_step ε hε)
  refine ⟨N,?_⟩
  filter_upwards [hc (ε/2) (by positivity)] with p h ho n hn hs
  have h₁ := abs_lt.mp (h ho n hs)
  have h₂ := abs_lt.mp (show |((n : ℝ)+1)*mass n-1| < ε by simpa only [Real.dist_eq] using hN n hn)
  rw [abs_lt]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem harmonic_steps {c : ℝ} (hc : Admissible c) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ p : ℕ in atTop, Odd p → ∀ n ≥ N, n < scale c p →
      |((n : ℝ)+1)*(step n p/(p : ℝ))-1/2| < ε :=
  harmonic_steps_of (uniform hc) ε hε

theorem centered_of {c : ℝ} (hc : 0 < c)
    (e : Tendsto (fun m => prefixValue (scale c (denom m)) (denom m)/(denom m : ℝ) -
        mean (scale c (denom m))/2) atTop (𝓝 0)) :
    Tendsto (fun m => prefixValue (scale c (denom m)) (denom m)/(denom m : ℝ) -
      log (log (denom m))/2) atTop (𝓝 ((offset+log c)/2)) := by
  have hr := real_mean.comp ((scale_top hc).comp denom_top)
  have hl := (log_scale hc).comp denom_top
  have h := e.add ((hr.add hl).div_const 2)
  rw [zero_add] at h
  apply h.congr
  intro m
  simp only [Function.comp_apply]
  ring

theorem centered {c : ℝ} (hc : Admissible c) :
    Tendsto (fun m => prefixValue (scale c (denom m)) (denom m)/(denom m : ℝ) -
      log (log (denom m))/2) atTop (𝓝 ((offset+log c)/2)) := by
  have e : Tendsto (fun m => prefixValue (scale c (denom m)) (denom m)/(denom m : ℝ) -
        mean (scale c (denom m))/2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ((vanishes hc).comp denom_top)
    exact Eventually.of_forall fun m => prefix_error _ m
  exact centered_of hc.1 e

#print axioms positive_steps
#print axioms strictly_increasing
#print axioms harmonic_steps
#print axioms centered
end Arxiv.«2501.03234».ThetaPositiveLogDepth
```

### ThetaLateDepthOvershoot

```lean
import ThetaPositiveLogDepth
import ThetaSingleDepthOvershoot

/-! Only late depths can supply the unresolved uniform overshoot in the exact OMA hypothesis. -/
noncomputable section
open Filter Topology Set Finset Real
namespace Arxiv.«2501.03234».ThetaLateDepthOvershoot
open ThetaLogarithmicDepthBudget ThetaFractionalOddGrid ThetaPositiveLogDepth
open ThetaGrowingOddPrefix ThetaCenteredOddPrefix ThetaPrefixGridEvidence.ThetaLongHaul

def AtScale (c C : ℝ) : Prop := ∀ᶠ p : ℕ in atTop, p.Prime → Odd p →
  prefixValue (scale c p) p ≤ (S p : ℝ)+C*p

def Late (c : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p : ℕ in atTop, p.Prime → Odd p →
  ∀ t : ℕ, scale c p ≤ t → t*t ≤ p → prefixValue t p ≤ (S p : ℝ)+C*p

private theorem finite_extension (N : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p ≤ N, 0 < p →
    ∀ t : ℕ, t*t ≤ p → prefixValue t p ≤ (S p : ℝ)+B*p := by
  let row (p : ℕ) := ∑ t ∈ range (N+1), |prefixValue t p-(S p : ℝ)|
  let B := ∑ p ∈ range (N+1), row p
  have hn (p : ℕ) : 0 ≤ row p := sum_nonneg (fun _ _ => abs_nonneg _)
  have hb : 0 ≤ B := sum_nonneg (fun k _ => hn k)
  refine ⟨B,hb,?_⟩
  intro p hp hpos t ht
  have h₁ : row p ≤ B := single_le_sum (fun k _ => hn k) (mem_range.mpr (by omega : p<N+1))
  have htm := (Nat.le_mul_self t).trans (ht.trans hp)
  have h₂ : |prefixValue t p-(S p : ℝ)| ≤ row p :=
    single_le_sum (fun k _ => abs_nonneg (prefixValue k p-(S p : ℝ))) (mem_range.mpr (by omega : t<N+1))
  have h₃ := le_mul_of_one_le_right hb (by exact_mod_cast hpos : (1 : ℝ) ≤ p)
  linarith [le_abs_self (prefixValue t p-(S p : ℝ))]

theorem exact_H3_of {c : ℝ} (hc : 0 < c) (hmono : ∀ᶠ p : ℕ in atTop, Odd p →
    StrictMonoOn (fun n => prefixValue n p) (Set.Iic (scale c p))) :
    OMA.R_Arxiv_2501_03234_conjecture_4_4_R1.H3 ↔ Late c := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,Eventually.of_forall ?_⟩
    intro p hp ho t _ ht
    simpa only [prefixValue,depthPrefixSum,RealECF.ecfPrefix_eq_explicit_rec] using h p hp ho t ht
  · rintro ⟨C,hC,h⟩
    have all : ∀ᶠ p : ℕ in atTop, p.Prime → Odd p → ∀ t : ℕ, t*t ≤ p →
        prefixValue t p ≤ (S p : ℝ)+C*p := by
      filter_upwards [h,hmono,eligible hc] with p h' hm he hp ho t ht
      by_cases hl : scale c p ≤ t
      · exact h' hp ho t hl ht
      · have hmono := (hm ho).monotoneOn (show t ∈ Set.Iic (scale c p) from ((Nat.lt_of_not_ge hl).le)) (Set.mem_Iic.mpr (le_refl (scale c p))) ((Nat.lt_of_not_ge hl).le)
        exact hmono.trans (h' hp ho _ le_rfl he)
    obtain ⟨N,hN⟩ := eventually_atTop.mp all
    obtain ⟨B,hB,hb⟩ := finite_extension N
    refine ⟨B+C,by linarith,?_⟩
    intro p hp ho t ht
    have h₁ : prefixValue t p ≤ (S p : ℝ)+(B+C)*p := by
      have hn : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
      by_cases hbig : N ≤ p
      · linarith only [hN p hbig hp ho t ht,mul_nonneg hB hn]
      · linarith only [hb p (by omega) hp.pos t ht,mul_nonneg hC hn]
    simpa only [prefixValue,depthPrefixSum,RealECF.ecfPrefix_eq_explicit_rec] using h₁

theorem exact_H3 {c : ℝ} (hc : Admissible c) :
    OMA.R_Arxiv_2501_03234_conjecture_4_4_R1.H3 ↔ Late c :=
  exact_H3_of hc.1 (strictly_increasing hc)

theorem at_scale_of_late {c : ℝ} (hc : Admissible c) (h : Late c) :
    ∃ C : ℝ, 0 ≤ C ∧ AtScale c C := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eligible hc.1] with p hm he hp ho
  exact hm hp ho _ le_rfl he

theorem original_lower {c C : ℝ} (hc : Admissible c) (h : AtScale c C)
    (b : ℝ) (hb : b < (offset+log c)/2-C) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Odd p → log (log p)/2+b < (S p : ℝ)/p := by
  have hlim := along_odd (P := fun p => b+C < prefixValue (scale c p) p/p-log (log p)/2)
    ((ThetaPositiveLogDepth.centered hc).eventually (lt_mem_nhds (show b+C < (offset+log c)/2 by linarith)))
  filter_upwards [h,hlim,eventually_gt_atTop (0 : ℕ)] with p hm h' hp hprime ho
  have hpos := (Nat.cast_pos.mpr hp : (0 : ℝ)<p)
  have hh : prefixValue (scale c p) p/p ≤ (S p : ℝ)/p+C := by
    rw [div_le_iff₀ hpos,add_mul,div_mul_cancel₀ _ hpos.ne']
    exact hm hprime ho
  linarith only [hh,h' ho]

#print axioms exact_H3
#print axioms at_scale_of_late
#print axioms original_lower
end Arxiv.«2501.03234».ThetaLateDepthOvershoot
```
