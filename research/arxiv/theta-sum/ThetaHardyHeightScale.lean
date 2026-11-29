import ThetaHardyBoundaryScales

/-! Normalization at a fixed positive multiple of the real square-root height. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyHeightScale
open ThetaHardySquareRootCutoff (root)
open ThetaOddHyperbolaCount (scale)

def cap (p : ℕ) (t : ℝ) : ℕ := ⌊root p/t⌋₊

theorem scale_ratio {ι : Type*} {l : Filter ι} {p H : ι → ℕ} {a : ℝ}
    (P : Tendsto p l atTop) (G : Tendsto H l atTop) (ha : 0<a)
    (r : Tendsto (fun i => (H i:ℝ)/root (p i)) l (𝓝 a)) :
    Tendsto (fun i => scale (H i)/(root (p i)*log (p i:ℝ))) l (𝓝 (a/2)) := by
  have D := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp P)
  have j := (((Real.continuousAt_log ha.ne').tendsto.comp r).const_add 1).div_atTop D
  have z := r.mul (j.add_const (1/2:ℝ))
  rw [zero_add,mul_one_div] at z
  apply z.congr'
  filter_upwards [P.eventually_gt_atTop 1,G.eventually_gt_atTop 0] with i pi hi
  have rt : 0<root (p i) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have lp := (Real.log_pos (show (1:ℝ)<p i by exact_mod_cast pi)).ne'
  change ((H i:ℝ)/root (p i))*((1+log ((H i:ℝ)/root (p i)))/log (p i:ℝ)+1/2)=_
  rw [log_div (Nat.cast_ne_zero.mpr hi.ne') rt.ne',show log (root (p i))=log (p i:ℝ)/2 from log_sqrt (Nat.cast_nonneg _)]
  unfold scale
  field_simp [rt.ne',lp]
  ring

theorem caps {ι : Type*} {l : Filter ι} {p : ι → ℕ}
    (P : Tendsto p l atTop) {t : ℝ} (ht : 0<t) (j : ℕ) :
    Tendsto (fun i => cap (p i) t+j) l atTop ∧
    Tendsto (fun i => ((cap (p i) t+j:ℕ):ℝ)/(p i).sqrt) l (𝓝 (1/t)) ∧
    Tendsto (fun i => scale (cap (p i) t+j)/(root (p i)*log (p i:ℝ))) l (𝓝 ((1/t)/2)) := by
  have R : Tendsto (fun i => root (p i)) l atTop := tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp P)
  have Q := R.atTop_div_const ht
  have F := (tendsto_nat_floor_div_atTop (R:=ℝ)).comp Q
  have G0 : Tendsto (fun i => cap (p i) t) l atTop := tendsto_nat_floor_atTop.comp Q
  have G : Tendsto (fun i => cap (p i) t+j) l atTop := tendsto_atTop_mono (fun i => Nat.le_add_right _ _) G0
  have Z := (tendsto_const_nhds (x:=(j:ℝ))).div_atTop R
  have N := (F.div_const t).add Z
  rw [add_zero] at N
  have h : Tendsto (fun i => ((cap (p i) t+j:ℕ):ℝ)/root (p i)) l (𝓝 (1/t)) := by
    apply N.congr
    intro i
    change ((cap (p i) t:ℝ)/(root (p i)/t))/t+j/root (p i)=_
    push_cast
    field_simp [ht.ne']
    <;> ring
  have rad : Tendsto (fun i => ((p i).sqrt:ℝ)/root (p i)) l (𝓝 1) := by
    simpa only [root,Function.comp_def,nat_floor_real_sqrt_eq_nat_sqrt] using (tendsto_nat_floor_div_atTop (R:=ℝ)).comp R
  refine ⟨G,?_,scale_ratio P G (by positivity) h⟩
  have X := h.div rad (by norm_num : (1:ℝ)≠0)
  rw [div_one] at X
  apply X.congr'
  filter_upwards [R.eventually_gt_atTop 0] with i ri
  exact div_div_div_cancel_right₀ ri.ne' _ _

#print axioms scale_ratio
#print axioms caps
end Arxiv.«2501.03234».ThetaHardyHeightScale
