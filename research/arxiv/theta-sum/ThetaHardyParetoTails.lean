import ThetaHardySharpQuarterTails

/-! The absolute height of a large original Hardy row has a Pareto tail in the moving window. -/
noncomputable section
open Filter Topology Real Finset
namespace Arxiv.«2501.03234».ThetaHardyParetoTails
open ThetaHardyThresholdWindows ThetaHardyThresholdSandwich ThetaHyperbolaDilation
open ThetaOddHyperbolaCount (scale)

theorem original {ι : Type*} {l : Filter ι} {p H : ι → ℕ} (hp : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1)
    (hH : Tendsto H l atTop) (h : Tendsto (fun i => (H i:ℝ)/(p i).sqrt) l (𝓝 0))
    {t : ℝ} (ht : 0<t) :
    Tendsto (fun i => ((above (p i) (t*((p i:ℝ)/H i))).card:ℝ)/(above (p i) ((p i:ℝ)/H i)).card)
      l (𝓝 t⁻¹) := by
  let L i := ⌊t⁻¹*(H i:ℝ)⌋₊
  let U i := L i+1
  have B := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hH
  have lr : Tendsto (fun i => (L i:ℝ)/H i) l (𝓝 t⁻¹) :=
    (tendsto_nat_floor_mul_div_atTop (inv_nonneg.mpr ht.le)).comp B
  have ur : Tendsto (fun i => (U i:ℝ)/H i) l (𝓝 t⁻¹) := by
    have J := lr.add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop B)
    rw [add_zero] at J
    apply J.congr
    intro i
    simp only [U,Function.comp_apply,Nat.cast_add,Nat.cast_one,add_div]
  have common {V : ι → ℕ} (vr : Tendsto (fun i => (V i:ℝ)/H i) l (𝓝 t⁻¹)) :
      Tendsto V l atTop ∧ Tendsto (fun i => ((above (p i) ((p i:ℝ)/V i)).card:ℝ)/scale (H i))
        l (𝓝 (2/π^2*t⁻¹)) := by
    obtain ⟨vg,vscale⟩ := dilation (inv_pos.mpr ht) hH vr
    refine ⟨vg,?_⟩
    have fine : Tendsto (fun i => (V i:ℝ)/(p i).sqrt) l (𝓝 0) := by
      have z := vr.mul h
      rw [mul_zero] at z
      apply z.congr'
      filter_upwards [hH.eventually_gt_atTop 0] with i hi
      field_simp [Nat.cast_ne_zero.mpr hi.ne']
    have c := (ThetaHardyMesoscopicCounts.original hp vg fine).mul vscale
    apply c.congr'
    filter_upwards [vg.eventually_gt_atTop 0] with i hi
    field_simp [(scale_pos hi).ne']
  obtain ⟨lg,low⟩ := common lr
  have upp := (common ur).2
  have both : ∀ᶠ i in l, (above (p i) ((p i:ℝ)/L i)).card≤(above (p i) (t*((p i:ℝ)/H i))).card ∧
      (above (p i) (t*((p i:ℝ)/H i))).card≤(above (p i) ((p i:ℝ)/U i)).card := by
    filter_upwards [lg.eventually_gt_atTop 0,hH.eventually_gt_atTop 0] with i li hi
    have P := Nat.cast_nonneg (α:=ℝ) (p i)
    have Lp : (0:ℝ)<L i := Nat.cast_pos.mpr li
    have Hp : (0:ℝ)<H i := Nat.cast_pos.mpr hi
    have Up : (0:ℝ)<U i := by dsimp [U];positivity
    have lo : (L i:ℝ)≤t⁻¹*H i := Nat.floor_le (by positivity)
    have up : t⁻¹*H i≤(U i:ℝ) := by simpa [U,L] using (Nat.lt_floor_add_one (t⁻¹*(H i:ℝ))).le
    rw [←div_eq_inv_mul,le_div_iff₀ ht] at lo
    rw [←div_eq_inv_mul,div_le_iff₀ ht] at up
    have lcmp : t*((p i:ℝ)/H i)≤(p i:ℝ)/L i := by
      rw [←mul_div_assoc,div_le_div_iff₀ Hp Lp]
      nlinarith only [mul_le_mul_of_nonneg_left lo P]
    have ucmp : (p i:ℝ)/U i≤t*((p i:ℝ)/H i) := by
      rw [←mul_div_assoc,div_le_div_iff₀ Up Hp]
      nlinarith only [mul_le_mul_of_nonneg_left up P]
    have anti {a b : ℝ} (k : a≤b) : above (p i) b ⊆ above (p i) a :=
      fun _ z => mem_filter.mpr ⟨(mem_filter.mp z).1,k.trans_lt (mem_filter.mp z).2⟩
    exact ⟨card_le_card (anti lcmp),card_le_card (anti ucmp)⟩
  have mid : Tendsto (fun i => ((above (p i) (t*((p i:ℝ)/H i))).card:ℝ)/scale (H i))
      l (𝓝 (2/π^2*t⁻¹)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low upp
    · filter_upwards [both,hH.eventually_gt_atTop 0] with i b hi
      exact div_le_div_of_nonneg_right (by exact_mod_cast b.1) (scale_pos hi).le
    · filter_upwards [both,hH.eventually_gt_atTop 0] with i b hi
      exact div_le_div_of_nonneg_right (by exact_mod_cast b.2) (scale_pos hi).le
  have C := mid.div (ThetaHardyMesoscopicCounts.original hp hH h) (by positivity)
  rw [mul_div_cancel_left₀ _ (by positivity : (2:ℝ)/π^2≠0)] at C
  apply C.congr'
  filter_upwards [hH.eventually_gt_atTop 0] with i hi
  exact div_div_div_cancel_right₀ (scale_pos hi).ne' _ _

#print axioms original
end Arxiv.«2501.03234».ThetaHardyParetoTails
