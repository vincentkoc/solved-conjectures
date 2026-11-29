import ThetaHardySignedTailCounts

/-! Each sign occupies asymptotically at least one quarter of the large canonical Hardy rows. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyQuarterTails
open ThetaHardyExtremeCutoff ThetaHardyThresholdSandwich ThetaHardyThresholdWindows
open ThetaHyperbolaDilation ThetaHardySignedTailCounts
open ThetaOddHyperbolaCount (scale)

def fraction (p H : ℕ) (neg : Bool) : ℝ :=
  (aboveSign p ((p:ℝ)/H) neg).card/( (above p ((p:ℝ)/H)).card : ℝ)

theorem original {ι : Type*} {l : Filter ι} {p H : ι → ℕ} (hp : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1)
    (hH : Tendsto H l atTop) (h : Tendsto (fun i => (H i:ℝ)/(p i).sqrt) l (𝓝 0))
    {ε : ℝ} (hε : 0<ε) : ∀ᶠ i in l,∀ neg : Bool,
      1/4-ε < fraction (p i) (H i) neg ∧ fraction (p i) (H i) neg < 3/4+ε := by
  let L i := innerCap (p i) (H i)
  let N i : ℝ := (above (p i) ((p i:ℝ)/H i)).card
  have pr := hp.mono fun _ hi => hi.1
  have a : Tendsto (fun i => (L i:ℝ)/H i) l (𝓝 1) := (ratios hH pr h).1
  have ⟨g,lg⟩ := dilation (by norm_num : (0:ℝ)<1) hH a
  have C := (ThetaPrimitiveHyperbolaAsymptotic.normalized.comp g).mul lg
  rw [mul_one] at C
  have P : Tendsto (fun i => ((labels (L i)).card:ℝ)/scale (H i)) l (𝓝 (2/π^2)) := by
    apply C.congr'
    filter_upwards [g.eventually_gt_atTop 0] with i hi
    dsimp only [Function.comp_apply]
    field_simp [(scale_pos hi).ne']
  have Z : Tendsto (fun i => (10:ℝ)*L i/scale (H i)) l (𝓝 0) := by
    have z := (a.const_mul 10).div_atTop (log_top.comp hH)
    apply z.congr
    intro i
    simp only [scale,Function.comp_apply,div_eq_mul_inv,mul_inv_rev]
    ring
  have M : Tendsto (fun i => N i/scale (H i)) l (𝓝 (2/π^2)) := ThetaHardyMesoscopicCounts.original hp hH h
  have Q := ((P.sub Z).div M (by positivity)).div_const 4
  rw [sub_zero,div_self (by positivity : (2:ℝ)/π^2≠0)] at Q
  have near := Q.eventually (lt_mem_nhds (show (1:ℝ)/4-ε<1/4 by linarith))
  have non := M.eventually (lt_mem_nhds (by positivity : (0:ℝ)<2/π^2))
  have E := (small_error pr h).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  have K := h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  filter_upwards [hp,hH.eventually_gt_atTop 0,g.eventually_gt_atTop 0,K,E,near,non] with i pi hi Li k e m non
  let : Fact (p i).Prime := ⟨pi.1⟩
  have ps : (0:ℝ)<(p i).sqrt := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr pi.1.pos)
  have kr := (div_lt_iff₀ ps).mp k
  have s2 : 2*H i≤(p i).sqrt := by exact_mod_cast (show (2:ℝ)*H i≤(p i).sqrt by linarith only [kr])
  obtain ⟨x,y,z,_⟩ := ThetaHardyMesoscopicCounts.cap_spec hi s2 e Li
  have sn := scale_pos hi
  have A : 0<N i := (div_pos_iff_of_pos_right sn).mp non
  have Lw (neg : Bool) : 1/4-ε<fraction (p i) (H i) neg := by
    have a := ThetaHardySignedTailCounts.lower pi.2 x y z neg
    change ((labels (L i)).card:ℝ)-10*L i≤4*(aboveSign (p i) ((p i:ℝ)/H i) neg).card at a
    unfold fraction
    change 1/4-ε < _/N i
    rw [lt_div_iff₀ A]
    change 1/4-ε<(((labels (L i)).card:ℝ)/scale (H i)-10*L i/scale (H i))/(N i/scale (H i))/4 at m
    rw [←sub_div,div_div_div_cancel_right₀ sn.ne',lt_div_iff₀ (by norm_num : (0:ℝ)<4),lt_div_iff₀ A] at m
    linarith only [a,m]
  intro neg
  have sum : fraction (p i) (H i) neg+fraction (p i) (H i) (!neg)=1 := by
    unfold fraction
    rw [←add_div,←Nat.cast_add,ThetaHardySignedTailCounts.split _ (by positivity),div_self A.ne']
  exact ⟨Lw neg,by linarith only [sum,Lw (!neg)]⟩

#print axioms original
end Arxiv.«2501.03234».ThetaHardyQuarterTails
