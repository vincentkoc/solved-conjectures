import ThetaHardyThresholdWindows
import ThetaPrimitiveHyperbolaAsymptotic

/-! Exact large-row tail count for each prime denominator in the moving range. -/
noncomputable section
open Filter Topology Real Finset
namespace Arxiv.«2501.03234».ThetaHardyMesoscopicCounts
open ThetaHardyExtremeCutoff ThetaHardyThresholdSandwich ThetaHardyThresholdWindows
open ThetaHyperbolaDilation
open ThetaOddHyperbolaCount (scale)

lemma cap_spec {p H : ℕ} [Fact p.Prime] (hH : 0<H)
    (hsmall : 2*H≤p.sqrt) (he : error p H<1) (hL : 0< innerCap p H) :
    innerCap p H≤p.sqrt ∧ 2*(innerCap p H)^2<p ∧
      (p:ℝ)/H+cost p<(p:ℝ)/innerCap p H ∧ cost p+(p:ℝ)/(outerCap p H+1:ℕ)≤(p:ℝ)/H := by
  have pp := (Fact.out : p.Prime).pos
  have P : (0:ℝ)<p := Nat.cast_pos.mpr pp
  have Hpos : (0:ℝ)<H := Nat.cast_pos.mpr hH
  have C : (0:ℝ)<cost p := by unfold cost;positivity
  have ep : 0<error p H := div_pos (mul_pos C Hpos) P
  have inner : (innerCap p H:ℝ) ≤ H/(1+2*error p H) := Nat.floor_le (by positivity)
  have outer : (H:ℝ)/(1-error p H)<(outerCap p H:ℝ)+1 := Nat.lt_floor_add_one _
  have emb : innerCap p H≤H := by
    exact_mod_cast inner.trans (div_le_self (Nat.cast_nonneg _) (by linarith))
  have hm : 2*(innerCap p H)^2<p := by
    have hh := Nat.mul_self_le_mul_self hsmall
    have sq := Nat.sqrt_le p
    have hpow := Nat.pow_le_pow_left emb 2
    nlinarith only [hh,sq,hpow,Nat.mul_pos hH hH]
  refine ⟨by omega,hm,?_,?_⟩
  · have I := (le_div_iff₀ (by positivity)).mp inner
    have Lp : (0:ℝ)< innerCap p H := Nat.cast_pos.mpr hL
    rw [lt_div_iff₀ Lp,add_mul,div_mul_eq_mul_div,←lt_sub_iff_add_lt,div_lt_iff₀ Hpos]
    unfold error at I
    field_simp at I
    nlinarith only [I,mul_pos (mul_pos C Hpos) Lp]
  · have O := (div_lt_iff₀ (sub_pos.mpr he)).mp outer
    push_cast
    rw [add_comm,←le_sub_iff_add_le,div_le_iff₀ (by positivity),sub_mul,div_mul_eq_mul_div,
      le_sub_iff_add_le,le_div_iff₀ Hpos]
    unfold error at O
    field_simp at O
    nlinarith only [O]

lemma caps {p H : ℕ} [Fact p.Prime] (hp : p%2=1) (hH : 0<H)
    (hsmall : 2*H≤p.sqrt) (he : error p H<1) (hL : 0< innerCap p H) :
    (labels (innerCap p H)).card ≤ (above p ((p:ℝ)/H)).card ∧
      (above p ((p:ℝ)/H)).card ≤ (labels (outerCap p H)).card := by
  obtain ⟨l,c,x,y⟩ := cap_spec hH hsmall he hL
  exact counts hp l c x y

theorem original {ι : Type*} {l : Filter ι} {p H : ι → ℕ}
    (hp : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (hH : Tendsto H l atTop)
    (h : Tendsto (fun i => (H i:ℝ)/(p i).sqrt) l (𝓝 0)) :
    Tendsto (fun i => ((above (p i) ((p i:ℝ)/H i)).card:ℝ)/scale (H i)) l (𝓝 (2/π^2)) := by
  have pr := hp.mono fun _ hi => hi.1
  obtain ⟨a,b⟩ := ratios hH pr h
  have common {U : ι → ℕ} (u : Tendsto (fun i => (U i:ℝ)/H i) l (𝓝 1)) :
      Tendsto U l atTop ∧ Tendsto (fun i => ((labels (U i)).card:ℝ)/scale (H i)) l (𝓝 (2/π^2)) := by
    have ⟨ug,ul⟩ := dilation (by norm_num : (0:ℝ)<1) hH u
    refine ⟨ug,?_⟩
    have L := (ThetaPrimitiveHyperbolaAsymptotic.normalized.comp ug).mul ul
    rw [mul_one] at L
    apply L.congr'
    filter_upwards [ug.eventually_gt_atTop 0] with i hi
    dsimp only [Function.comp_apply]
    field_simp [(scale_pos hi).ne']
  obtain ⟨ag,al⟩ := common a
  have bl := (common b).2
  have Z := (small_error pr h).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  have K := h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have both : ∀ᶠ i in l,
      (labels (innerCap (p i) (H i))).card≤(above (p i) ((p i:ℝ)/H i)).card ∧
      (above (p i) ((p i:ℝ)/H i)).card≤(labels (outerCap (p i) (H i))).card := by
    filter_upwards [hp,hH.eventually_gt_atTop 0,ag.eventually_gt_atTop 0,K,Z] with i pi hh hi k z
    let : Fact (p i).Prime := ⟨pi.1⟩
    have ps : (0:ℝ)<(p i).sqrt := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr pi.1.pos)
    have t := (div_lt_iff₀ ps).mp k
    have eq : (2:ℝ)*H i≤(p i).sqrt := by linarith only [t]
    exact caps pi.2 hh (by exact_mod_cast eq) z hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' al bl
  · filter_upwards [both,hH.eventually_gt_atTop 0] with i hi hI
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi.1) (scale_pos hI).le
  · filter_upwards [both,hH.eventually_gt_atTop 0] with i hi hI
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi.2) (scale_pos hI).le

#print axioms caps
#print axioms original
end Arxiv.«2501.03234».ThetaHardyMesoscopicCounts
