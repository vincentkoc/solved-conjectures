import ThetaDivisibleDiagonal

/-! All positive odd lattice points under a product cutoff, with a linear counting error. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaOddHyperbolaCount
open ThetaDivisibleDiagonal

def half (n : ℕ) := (n+1)/2
def raw (H : ℕ) := ∑ j∈range (half H),half (H/(2*j+1))
def scale (H : ℕ) : ℝ := H*(1+log H)

lemma cell (H : ℕ) {a : ℕ} (ha : 0<a) :
    |(half (H/a):ℝ)-(H:ℝ)/(2*a)|≤1 := by
  have q := Nat.div_mul_le_self H a
  have r := Nat.mod_lt H ha
  have e := Nat.mod_add_div H a
  have hl : H<(H/a+1)*a := by nlinarith only [r,e]
  have h1 : 2*half (H/a)≤H/a+1 := by unfold half;omega
  have h2 : H/a≤2*half (H/a) := by unfold half;omega
  have q' : (H/a:ℕ)*(a:ℝ)≤H := by exact_mod_cast q
  have r' : (H:ℝ)<((H/a:ℕ)+1)*(a:ℝ) := by exact_mod_cast hl
  have n1 : 2*(half (H/a):ℝ)≤(H/a:ℕ)+1 := by exact_mod_cast h1
  have n2 : ((H/a:ℕ):ℝ)≤2*(half (H/a):ℝ) := by exact_mod_cast h2
  have ap : (0:ℝ)<a := Nat.cast_pos.mpr ha
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right n2 ap.le,r',ap]
  · rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right n1 ap.le,q',ap]

lemma error (H : ℕ) : |(raw H:ℝ)-(H:ℝ)/2*oddHarmonic (half H)|≤half H := by
  unfold raw oddHarmonic
  rw [Nat.cast_sum,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j∈range (half H),(1:ℝ) := by
      apply sum_le_sum
      intro j _
      have h := cell H (a:=2*j+1) (by omega)
      push_cast at h
      rwa [show (H:ℝ)/(2*(2*(j:ℝ)+1))=(H:ℝ)/2*(2*(j:ℝ)+1)⁻¹ by rw [div_mul_eq_div_div];rfl] at h
    _ = _ := by simp

lemma main_bound {H : ℕ} (hH : 0<H) : |(raw H:ℝ)-scale H/4|≤3*H := by
  let N := half H
  have hp : (1:ℝ)≤H := by exact_mod_cast hH
  have hN : (N:ℝ)≤H := by exact_mod_cast (show N≤H by dsimp [N,half];omega)
  have lo : (H:ℝ)≤2*((N:ℝ)+1) := by exact_mod_cast (show H≤2*(N+1) by dsimp [N,half];omega)
  have hi : (N:ℝ)+1≤2*H := by linarith
  have Hr : (0:ℝ)<H := by positivity
  have L := log_le_log Hr lo
  rw [log_mul (by norm_num) (by positivity)] at L
  have U := log_le_log (by positivity : 0<(N:ℝ)+1) hi
  rw [log_mul (by norm_num) Hr.ne'] at U
  have log2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have a := oddHarmonic_log N
  have left : log H/2-1≤oddHarmonic N := by linarith only [L,log2,a.1]
  have right : oddHarmonic N≤log H/2+2 := by linarith only [U,log2,a.2]
  have er := abs_le.mp (error H)
  change -(N:ℝ)≤(raw H:ℝ)-(H:ℝ)/2*oddHarmonic N ∧ _ at er
  rw [abs_le,scale]
  constructor <;> nlinarith only [er.1,er.2,hN,mul_le_mul_of_nonneg_left left Hr.le,
    mul_le_mul_of_nonneg_left right Hr.le, Hr]

theorem normalized : Tendsto (fun H : ℕ => (raw H:ℝ)/scale H) atTop (𝓝 (1/4)) := by
  have l := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have up : Tendsto (fun H : ℕ => 1+log H) atTop atTop := tendsto_atTop_add_const_left _ _ l
  have z : Tendsto (fun H : ℕ => 3/(1+log H)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop up
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ z
  filter_upwards [eventually_gt_atTop 0] with H hH
  have hp : (0:ℝ)<H := Nat.cast_pos.mpr hH
  have hs : 0<1+log H := by linarith [log_nonneg (show (1:ℝ)≤H by exact_mod_cast hH)]
  have sp : 0< scale H := mul_pos hp hs
  rw [Real.norm_eq_abs,show (raw H:ℝ)/scale H-1/4=((raw H:ℝ)-scale H/4)/scale H by field_simp <;> ring,
    abs_div,abs_of_pos sp]
  have b := div_le_div_of_nonneg_right (main_bound hH) sp.le
  apply b.trans_eq
  unfold scale
  field_simp

#print axioms main_bound
#print axioms normalized
end Arxiv.«2501.03234».ThetaOddHyperbolaCount
