import ThetaHardyAllHeightBalance
import ThetaHardyBalancedProgressions
import ThetaPrimeProgressions

/-! In every reduced progression the balanced large-row primes with a positive original theta sum have divergent reciprocal mass. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyAllHeightProgressions
open ThetaPrimeProgressions
open ThetaHardyPrimeSignBalance (unbalanced)

theorem original {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {t ε δ : ℝ}
    (ht : 0<t) (he : 0<ε) (hd : 0<δ) :
    ¬Summable (primeRecip (fun p => (p:ZMod q)=a ∧ ¬unbalanced t ε p ∧
      |(S p:ℝ)/((p:ℝ)*log p)-1/2|<δ)) := by
  classical
  intro hg
  apply nonsummable_good_class ha hd
  have b := summable_primeRecip_of_count (unbalanced t ε) (ThetaHardyAllHeightBalance.exceptions ht he)
  apply Summable.of_nonneg_of_le (fun n => by unfold primeRecip;split_ifs <;> positivity) _ (hg.add b)
  intro p
  by_cases prime : p.Prime <;> by_cases r : (p:ZMod q)=a <;> by_cases u : unbalanced t ε p <;>
    simp [primeRecip,prime,r,u] <;> split_ifs <;> simp

theorem one_mod_eight {t ε : ℝ} (ht : 0<t) (he : 0<ε) :
    ¬Summable (primeRecip (fun p => (p:ZMod 8)=1 ∧ ¬unbalanced t ε p ∧
      |(S p:ℝ)/((p:ℝ)*log p)-1/2|<1/4)) :=
  original (isUnit_one (M:=ZMod 8)) ht he (by norm_num)

open Finset Filter Real Topology
open ThetaHardyPredictionPolarity ThetaHardyHeightScale ThetaHardyQuarterLabels ThetaHardyBoundarySignCounts
open ThetaHardyThresholdSandwich ThetaHardyExtremeCutoff ThetaHardySignedTailCounts
open ThetaHardySquareRootCutoff (root)
open ThetaOddHyperbolaCount (scale)

theorem each_prime {ι : Type*} {l : Filter ι} {p : ι → ℕ}
    (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop) {t ε : ℝ} (ht : 0<t) (he : 0<ε) :
    ∀ᶠ i in l,∀ neg : Bool,1/4-ε <fraction (p i) (t*√(p i:ℝ)) neg ∧
      fraction (p i) (t*√(p i:ℝ)) neg<3/4+ε := by
  let H i := cap (p i) t
  let D i := root (p i)*log (p i:ℝ)
  let N i : ℝ := (above (p i) (t*root (p i))).card
  have tp : 0<t := by linarith
  have A : 0<1/(π^2*t) := by positivity
  obtain ⟨G,r,S⟩ := caps P tp 0
  simp only [Nat.add_zero] at G r S
  have M := (ThetaPrimitiveHyperbolaAsymptotic.normalized.comp G).mul S
  have v : 2/π^2*((1/t)/2)=1/(π^2*t) := by ring
  rw [v] at M
  have B : Tendsto (fun i => ((labels (H i)).card:ℝ)/D i) l (𝓝 (1/(π^2*t))) := by
    apply M.congr'
    filter_upwards [G.eventually_gt_atTop 0] with i hi
    exact div_mul_div_cancel₀ (ThetaHyperbolaDilation.scale_pos hi).ne'
  have Z := S.div_atTop (ThetaHyperbolaDilation.log_top.comp G)
  have tiny : Tendsto (fun i => (H i:ℝ)/D i) l (𝓝 0) := by
    apply Z.congr'
    filter_upwards [G.eventually_gt_atTop 0] with i hi
    change (scale (H i)/D i)/(1+log (H i:ℝ))=_
    unfold scale
    have pos := ThetaHardyTotalLabelWeight.log_pos (show 0<H i from hi)
    change 0<1+log (H i:ℝ) at pos
    field_simp [pos.ne']
  have T := ThetaHardyAllHeightTails.original pr P ht
  have both (neg : Bool) : ∀ᶠ i in l,1/4-ε<fraction (p i) (t*root (p i)) neg := by
    have E := ThetaHardyAllHeightSigns.error pr P ht neg
    have L := (E.add ((B.sub (tiny.const_mul 10)).div_const 4)).div T A.ne'
    rw [mul_zero,sub_zero,zero_add,show (1/(π^2*t)/4)/(1/(π^2*t))=1/4 by field_simp [Real.pi_ne_zero,tp.ne']] at L
    have lo := L.eventually (lt_mem_nhds (show (1:ℝ)/4-ε<1/4 by linarith))
    have small := (ThetaHardyBoundaryScales.products P r).2.2.1
    filter_upwards [pr,P.eventually_gt_atTop 1,lo,T.eventually (lt_mem_nhds A),small.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
      with i pi pi1 z nz hr
    have d : 0<D i := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr pi.1.pos)) (Real.log_pos (by exact_mod_cast pi1 : (1:ℝ)<p i))
    have nn : 0<N i := (div_pos_iff_of_pos_right d).mp nz
    change (H i:ℝ)/p i<1 at hr
    rw [div_lt_iff₀ (Nat.cast_pos.mpr pi.1.pos),one_mul] at hr
    have less : H i<p i := by exact_mod_cast hr
    let O : ℝ := (aboveSign (p i) (t*root (p i)) neg).card
    let K : ℝ := (selected (p i) (H i) neg).card
    have lower := ThetaHardyQuarterLabels.lower pi.1 less neg
    have inc : chosen (p i) (H i) neg ⊆ selected (p i) (H i) neg :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    have cc : ((chosen (p i) (H i) neg).card:ℝ)≤K := by dsimp [K];exact_mod_cast card_le_card inc
    change 1/4-ε<((O-K)/D i+(((labels (H i)).card:ℝ)/D i-10*((H i:ℝ)/D i))/4)/(N i/D i) at z
    have q : ((O-K)/D i+(((labels (H i)).card:ℝ)/D i-10*((H i:ℝ)/D i))/4)/(N i/D i)=
        (4*(O-K)+(labels (H i)).card-10*(H i:ℝ))/(4*N i) := by field_simp [d.ne',nn.ne'];ring
    rw [q,lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) nn)] at z
    change 1/4-ε<O/N i
    rw [lt_div_iff₀ nn]
    linarith only [cc,lower,z]
  filter_upwards [both true,both false,T.eventually (lt_mem_nhds A),P.eventually_gt_atTop 1] with i pos neg z pi s
  have d : 0<D i := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0<p i))) (Real.log_pos (by exact_mod_cast pi : (1:ℝ)<p i))
  have nn : 0<N i := (div_pos_iff_of_pos_right d).mp z
  have sum : fraction (p i) (t*root (p i)) false+fraction (p i) (t*root (p i)) true=1 := by
    unfold fraction
    rw [←add_div,←Nat.cast_add,show true=(!false) by decide,ThetaHardySignedTailCounts.split (p i) (y:=t*root (p i)) (mul_nonneg tp.le (Real.sqrt_nonneg _)) false,div_self nn.ne']
  change 1/4-ε<fraction (p i) (t*root (p i)) s ∧ fraction (p i) (t*root (p i)) s<3/4+ε
  cases s <;> constructor <;> linarith only [pos,neg,sum]


end Arxiv.«2501.03234».ThetaHardyAllHeightProgressions
#print axioms Arxiv.«2501.03234».ThetaHardyAllHeightProgressions.original
#print axioms Arxiv.«2501.03234».ThetaHardyAllHeightProgressions.one_mod_eight

#print axioms Arxiv.«2501.03234».ThetaHardyAllHeightProgressions.each_prime
