import ThetaHardyTrimmedWindow
import ThetaHardyThresholdWindows

/-! A real pointwise error budget gives explicit inner and outer hyperbolas. -/
noncomputable section
open Filter Real Topology
namespace Arxiv.«2501.03234».ThetaHardyMovingBudget
open ThetaHardyThresholdWindows (floor_limit)

def inner (H : ℕ) (e : ℝ) : ℕ := ⌊(H:ℝ)/(1+2*e)⌋₊
def outer (H : ℕ) (e : ℝ) : ℕ := ⌊(H:ℝ)/(1-e)⌋₊

theorem ratios {ι : Type*} {l : Filter ι} {H : ι → ℕ} {e : ι → ℝ}
    (hH : Tendsto H l atTop) (dz : Tendsto e l (𝓝 0)) :
    Tendsto (fun i => (inner (H i) (e i):ℝ)/H i) l (𝓝 1) ∧
    Tendsto (fun i => (outer (H i) (e i):ℝ)/H i) l (𝓝 1) := by
  have h1 := (tendsto_const_nhds (x:=(1:ℝ))).add (dz.const_mul 2)
  have h2 := (tendsto_const_nhds (x:=(1:ℝ))).sub dz
  simp only [mul_zero,add_zero,sub_zero] at h1 h2
  have single (a : ι → ℝ) (ha : Tendsto a l (𝓝 1)) :
      Tendsto (fun i => (⌊(H i:ℝ)/a i⌋₊:ℝ)/H i) l (𝓝 1) := by
    have hpos := ha.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))
    apply floor_limit hH _ (by filter_upwards [hpos] with i hi;exact div_nonneg (Nat.cast_nonneg _) hi.le)
    have inv := ha.inv₀ (by norm_num : (1:ℝ)≠0)
    rw [inv_one] at inv
    apply inv.congr'
    filter_upwards [hH.eventually_gt_atTop 0] with i hi
    field_simp [Nat.cast_ne_zero.mpr hi.ne']
  exact ⟨single _ h1,single _ h2⟩

theorem gaps {p H : ℕ} (pp : 0<p) (hH : 0<H) {C : ℝ} (cpos : 0<C)
    (he : C*H/p<1) (hL : 0< inner H (C*H/p)) :
    inner H (C*H/p)≤H ∧ (p:ℝ)/H+C<(p:ℝ)/inner H (C*H/p) ∧
    C+(p:ℝ)/(outer H (C*H/p)+1:ℕ)≤(p:ℝ)/H := by
  have P : (0:ℝ)<p := Nat.cast_pos.mpr pp
  have Hpos : (0:ℝ)<H := Nat.cast_pos.mpr hH
  have ep : 0<(C*H/p) := div_pos (mul_pos cpos Hpos) P
  have low : (inner H (C*H/p):ℝ) ≤ H/(1+2*(C*H/p)) := Nat.floor_le (by positivity)
  have high : (H:ℝ)/(1-(C*H/p))<(outer H (C*H/p):ℝ)+1 := Nat.lt_floor_add_one _
  set L := inner H (C*H/p)
  set U := outer H (C*H/p)
  have emb : L≤H := by
    exact_mod_cast low.trans (div_le_self (Nat.cast_nonneg _) (by linarith))
  refine ⟨emb,?_,?_⟩
  · have I := (le_div_iff₀ (by positivity)).mp low
    have Lp : (0:ℝ)<L := Nat.cast_pos.mpr hL
    rw [lt_div_iff₀ Lp,add_mul,div_mul_eq_mul_div,←lt_sub_iff_add_lt,div_lt_iff₀ Hpos]
    field_simp at I
    nlinarith only [I,mul_pos (mul_pos cpos Hpos) Lp]
  · have O := (div_lt_iff₀ (sub_pos.mpr he)).mp high
    push_cast
    rw [add_comm,←le_sub_iff_add_le,div_le_iff₀ (by positivity),sub_mul,div_mul_eq_mul_div,
      le_sub_iff_add_le,le_div_iff₀ Hpos]
    field_simp at O
    nlinarith only [O]

#print axioms ratios
#print axioms gaps
end Arxiv.«2501.03234».ThetaHardyMovingBudget
