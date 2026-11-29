import ThetaHardyBoundarySigns

/-! Every fixed cut t√p above the error barrier retains a quarter of each sign by count. -/
noncomputable section
open Finset Filter Real Topology
namespace Arxiv.«2501.03234».ThetaHardyBoundarySignCounts
open ThetaHardyPredictionPolarity ThetaHardyHeightScale ThetaHardyQuarterLabels
open ThetaHardyThresholdSandwich ThetaHardyExtremeCutoff ThetaHardySignedTailCounts
open ThetaHardySquareRootCutoff (root)
open ThetaOddHyperbolaCount (scale)

def fraction (p : ℕ) (y : ℝ) (neg : Bool) := (aboveSign p y neg).card/((above p y).card:ℝ)

theorem original {ι : Type*} {l : Filter ι} {p : ι → ℕ}
    (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop) {t ε : ℝ} (ht : 4<t) (he : 0<ε) :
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
  have T := ThetaHardySquareRootTails.original pr P ht
  have both (neg : Bool) : ∀ᶠ i in l,1/4-ε<fraction (p i) (t*root (p i)) neg := by
    have E := ThetaHardyBoundarySigns.error pr P ht neg
    have L := (E.add ((B.sub (tiny.const_mul 10)).div_const 4)).div T A.ne'
    rw [mul_zero,sub_zero,zero_add,show (1/(π^2*t)/4)/(1/(π^2*t))=1/4 by field_simp [Real.pi_ne_zero,tp.ne']] at L
    have lo := L.eventually (lt_mem_nhds (show (1:ℝ)/4-ε<1/4 by linarith))
    have small : 1/t<1 := (div_lt_one tp).mpr (by linarith)
    filter_upwards [pr,P.eventually_gt_atTop 1,lo,T.eventually (lt_mem_nhds A),r.eventually (gt_mem_nhds small)]
      with i pi pi1 z nz hr
    have d : 0<D i := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr pi.1.pos)) (Real.log_pos (by exact_mod_cast pi1 : (1:ℝ)<p i))
    have nn : 0<N i := (div_pos_iff_of_pos_right d).mp nz
    have sp : 0<(p i).sqrt := Nat.sqrt_pos.mpr pi.1.pos
    change (H i:ℝ)/(p i).sqrt<1 at hr
    rw [div_lt_iff₀ (Nat.cast_pos.mpr sp),one_mul] at hr
    have less : H i<p i := (show H i<(p i).sqrt by exact_mod_cast hr).trans (Nat.sqrt_lt_self pi.1.one_lt)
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

#print axioms original
end Arxiv.«2501.03234».ThetaHardyBoundarySignCounts
