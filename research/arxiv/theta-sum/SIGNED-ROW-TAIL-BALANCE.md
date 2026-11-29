# Both sides of the theta row remainder have order \(p\log^2p\)

For an even index \(0<h<p\), let \(A_h\) be the signed even-continued-fraction prefix of depth \(t_h\) used in OMA's reduction, and let \(s_h=S'(h,p)\) be the original integer row. Write \(v_-=\sum_h(A_h-s_h)_+\) and \(v_+=\sum_h(s_h-A_h)_+\). For every sufficiently large odd prime, simultaneously for all choices \(t_h^2\le p\),
\[
 \frac{p(1+\log p)^2}{49152}\ \le\ v_-,v_+\ \le\ 14p(1+\log p)^2 .
\]
The upper estimate holds at arbitrary depths. For each sign the stronger lower bound \(p\log^2p/12288\) holds for any real row values \(|A_h|\le t\), \(t^2\le p\). [Uniform order](ThetaPrefixVariationOrder.lean) · [Arbitrary row approximants](ThetaRowVariationLower.lean) · [Pinned row and sum](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

## Kernel replay

Independent Lean 4.33.1 replay checked 77 modules, including the 56 notebook sources, the pinned DeepMind source, three external OMA modules and seventeen exact prefix adapters. All 190 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## The signed balance

At constant depth \(t\), the excess \(P_t(p)-S(p)\) equals \(v_- - v_+\). OMA's H3 is equivalent to the existence of \(D\ge0\) such that eventually at every odd prime and every \(t^2\le p\),
\[
 \frac{v_-}{v_+}\ \le\ 1+\frac{D}{(1+\log p)^2}.
\]
The denominator is eventually positive uniformly in the depth. The equivalence absorbs the finitely many smaller primes and their eligible depths in the constant. [Relative criterion](ThetaRelativeOvershoot.lean) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/21388)

There is also a sufficient condition solely at \(T=\lfloor\log p\,\log\log p/(4k)\rfloor\), with \(k\) from the superlogarithmic prefix theorem. If \(v_-/v_+\le 1+\log\log p/[28(1+\log p)^2]\) at that depth for every sufficiently large odd prime, then \(S(p)/p>\frac12\log\log\log p+b\) eventually for every \(b<(\gamma-\Delta-\log(4k))/2\). This implies the pinned Conjecture 4.4 with its original quantifiers. The required ratio bounds remain open. [Prefix constants and centered limit](ALL-LOGARITHMIC-DEPTHS.md) · [Original paper, v3](https://arxiv.org/pdf/2501.03234v3#page=4)

## Proof

For odd coprime \(u,b\) with \(16(ub)^2\le p\), summing the two parity waves on a common grid gives an unsigned-orientation correlation at least \(p/(2ub)\). For every odd \(b\ge3\), the reduced residues \(j<b\) split equally by parity. Near \(jp/b\) the constructed numerators give distinct even rows of the prescribed sign, of magnitude larger than the permitted prefix error. Summing reciprocal weights over these labels gives the lower bound for both signs. This uses the totient divisor identity and treats every sufficiently large prime. The earlier exact row values require a fixed congruence progression. [Grid estimate](ThetaRationalRowGrid.lean) · [Injectivity](ThetaRowLabelPacking.lean) · [Totient mass](ThetaOddTotientMass.lean) · [Earlier long rows](RATIONAL-ROWS.md)

Fourier inversion over each slope gives \(\sum_h|s_h|\le p(1+4H_{\lfloor p/2\rfloor}^2)\). Each prefix has absolute value bounded by the number of ordinary subtractive Euclid steps, up to its initial step. To sum those costs, charge each visited state to a positive representation \(ca+db=p\). Each state has at most one predecessor. Choosing the smaller factor in each product and counting compatible residues bounds the number of representations by \(4p(1+H_{\lfloor\sqrt p\rfloor}^2)\). Yao and Knuth already obtained the classical average subtractive cost. Here the finite count bounds signed prefix truncations of the original rows. Liu and Zhang estimate individual Hardy rows near rationals and obtain even power means. Their Lemmas 3 and 4 also imply the order of the upper bound for the sum of absolute terminal rows by comparison with two classical Dedekind sums. Liu also studies different short-interval averages. [Liu and Zhang, Lemma 5](https://www.i-repository.net/contents/osakacu/sugaku/111F0000002-04104-1.pdf#page=4) · [Absolute row estimate](ThetaAbsoluteHardyRows.lean) · [Euclidean cost](ThetaSubtractivePrefixCost.lean) · [State count](ThetaPrimeSubtractiveCount.lean) · [Yao and Knuth](https://pubmed.ncbi.nlm.nih.gov/16592294/) · [Liu](https://www.emis.de/journals/AMAPN/vol28_1/28_01.pdf)

## Exact source adapter

Run the notebook's focused replay on `ThetaRelativeOvershoot`. Use the pinned OMA parent and accepted H1/H2 modules and the documented adapters through the superlogarithmic prefix note, then compile the following module. Its final declaration takes the one-depth threshold as an explicit hypothesis and uses the type of the canonical conjecture. [Prefix adapter chain](ALL-LOGARITHMIC-DEPTHS.md) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589)

### ThetaEndpointBalance

```lean
import ThetaRelativeOvershoot
import ThetaReturnDepthObstruction

/-! Exact OMA H3 and a sufficient relative margin for the original pointwise growth. -/
noncomputable section
open Filter Finset Topology Real
namespace Arxiv.«2501.03234».ThetaEndpointBalance
open ThetaRelativeOvershoot ThetaPrefixVariationOrder ThetaSubtractivePrefixCost ThetaEvenRowTransfer
open ThetaSignedRowRemainder ThetaGrowingOddPrefix ThetaSuperlogDepthSchedule ThetaSuperlogOddPrefix
open ThetaReturnDepthObstruction ThetaSlowReturnParameters ThetaCenteredOddPrefix ThetaFractionalOddGrid
open ThetaPrefixGridEvidence.ThetaLongHaul

lemma match_prefix (p t : ℕ) :
    ∑ h ∈ evenRows p, approx p (fun _ => t) h = prefixValue t p := by
  simp only [approx,prefixValue,depthPrefixSum,evenRows,Int.cast_sum,RealECF.ecfPrefix_eq_explicit_rec,ecf]

lemma exact_loss {p : ℕ} [Fact p.Prime] (hp : p%2=1) (t : ℕ) :
    part p 1 t-part p 0 t=prefixValue t p-(S p : ℝ) := by
  have h := signed_difference hp (approx p (fun _ => t))
  rwa [match_prefix] at h

theorem exact_H3 : OMA.R_Arxiv_2501_03234_conjecture_4_4_R1.H3 ↔ Relative := by
  rw [← iff_relative]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro p hp ho t ht
    let : Fact p.Prime := ⟨hp⟩
    rw [exact_loss (Nat.odd_iff.mp ho)]
    have hh : prefixValue t p ≤ (S p : ℝ)+C*p := by
      simpa only [prefixValue,depthPrefixSum,RealECF.ecfPrefix_eq_explicit_rec] using h p hp ho t ht
    linarith
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro p hp ho t ht
    let : Fact p.Prime := ⟨hp⟩
    have hh := h p hp ho t ht
    rw [exact_loss (Nat.odd_iff.mp ho)] at hh
    have he : prefixValue t p ≤ (S p : ℝ)+C*p := by linarith
    simpa only [prefixValue,depthPrefixSum,RealECF.ecfPrefix_eq_explicit_rec] using he

def Threshold : Prop := ∀ᶠ p : ℕ in atTop, p.Prime → Odd p →
  ratio p (depth p) ≤ 1+(log (log p)/28)/ThetaPrefixVariationOrder.scale p

theorem positive_margin (b : ℝ) (hb : b < (offset-log (4*cost))/2) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Odd p →
      ratio p (depth p) ≤ 1+(log (log p)/28)/ThetaPrefixVariationOrder.scale p →
        log (log (log p))/2+b < (S p : ℝ)/p := by
  have hlim := along_odd (P := fun p => b < prefixValue (depth p) p/p-ThetaReturnDepthObstruction.center p)
    (ThetaSuperlogOddPrefix.centered.eventually (lt_mem_nhds hb))
  have hlo : Tendsto (fun p : ℕ => log p) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim,baseline,ThetaSuperlogDepthSchedule.eligible,hlo.eventually_ge_atTop 1] with p hprefix hb' he hl hp ho hr
  let : Fact p.Prime := ⟨hp⟩
  have hpos : (0 : ℝ)<p := Nat.cast_pos.mpr hp.pos
  have hlog := Real.log_nonneg hl
  have h := loss_of_ratio hp ho ((hb' hp ho _ he).2) (div_nonneg hlog (by norm_num : (0 : ℝ) ≤ 28)) hr
  rw [exact_loss (Nat.odd_iff.mp ho)] at h
  have hh : prefixValue (depth p) p/p-(S p : ℝ)/p ≤ log (log p)/2 := by
    rw [← sub_div,div_le_iff₀ hpos]
    linarith only [h]
  have hbase := hprefix ho
  unfold ThetaReturnDepthObstruction.center at hbase
  linarith only [hbase,hh]

theorem original_growth (h : Threshold) (n : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Odd p → n*(p : ℤ) < S p := by
  let b := (offset-log (4*cost))/2-1
  have hb : b < (offset-log (4*cost))/2 := by dsimp [b]; linarith
  have ht : Tendsto (fun p : ℕ => log (log (log p))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [h,positive_margin b hb,ht.eventually_gt_atTop (2*((n : ℝ)-b))] with p hr hm hh hp ho
  have he := hm hp ho (hr hp ho)
  have hn : (n : ℝ) < (S p : ℝ)/p := by linarith
  exact_mod_cast (lt_div_iff₀ (Nat.cast_pos.mpr hp.pos : (0 : ℝ)<p)).mp hn

theorem pinned_growth (h : Threshold) : type_of% @Arxiv.«2501.03234».conjecture_4_4 := by
  intro n
  filter_upwards [original_growth h n] with p hh hp ho
  exact_mod_cast hh hp ho

#print axioms pinned_growth
#print axioms exact_H3
#print axioms positive_margin
#print axioms original_growth
end Arxiv.«2501.03234».ThetaEndpointBalance
```
