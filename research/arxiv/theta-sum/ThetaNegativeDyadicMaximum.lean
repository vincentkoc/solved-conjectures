import ThetaCompositeExtremeUpper
import ThetaNegativeCompositePeaks

/-! Sharp order of the greatest negative normalized theta sum in each dyadic block. -/
namespace Arxiv.«2501.03234».ThetaNegativeDyadicMaximum
open Filter Finset Real ThetaNegativeRunBudget ThetaNegativePeakScales ThetaNegativeCompositePeaks
open scoped Topology
noncomputable section

def values (X : ℕ) := insert (1:ℝ) (((Ioc X (2*X)).filter Odd).image (fun n => -((S n:ℝ)/n)))
def peak (X : ℕ) := (values X).max' (insert_nonempty ..)

theorem one_le (X : ℕ) : 1≤peak X := le_max' _ _ (mem_insert_self ..)

theorem lower {a : ℝ} (ha : 0<a) (ha' : a<log 2) : ∀ᶠ X : ℕ in atTop,exp (a*W X)≤peak X := by
  have H := peaks (s:=1) (by decide) (θ:=1) (by norm_num) (by norm_num) ha (by simpa using ha')
  filter_upwards [H] with X hx
  obtain ⟨n,hn,ho,hh,B⟩ := hx
  have hub : n≤2*X := by
    rw [rpow_one] at hh
    have H : ((n+2*1:ℕ):ℝ)≤(2*X:ℕ) := by push_cast at hh ⊢;linarith
    exact le_trans (by omega : n≤n+2*1) (by exact_mod_cast H)
  have hs := (B 0 (by decide)).2
  simp only [Nat.mul_zero,Nat.add_zero] at hs
  have hm : -((S n:ℝ)/n)∈values X := mem_insert_of_mem (mem_image.mpr ⟨n,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn,hub⟩,ho⟩,rfl⟩)
  exact (by linarith only [hs] : exp (a*W X)≤ -((S n:ℝ)/n)).trans (le_max' _ _ hm)

theorem upper {b : ℝ} (hb : log 2<b) : ∀ᶠ X : ℕ in atTop,peak X≤exp (b*W X) := by
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have ha' := (by positivity : 0<log (2:ℝ)).trans ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ThetaCompositeExtremeUpper.original ha)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2,T_top.eventually_gt_atTop 0,
    L_top.eventually_ge_atTop (a*log 2/(b-a)),L_top.eventually_gt_atTop 1] with X hX hx hT hL hLg
  have hw : 0≤W X := div_nonneg (by linarith) hT.le
  apply max'_le
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact one_le_exp (mul_nonneg (ha'.trans hab).le hw)
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
  obtain ⟨⟨hl,hu⟩,ho⟩ := mem_filter.mp hn |>.imp_left mem_Ioc.mp
  have hLX : L X≤L n := log_le_log (by exact_mod_cast (show 0<X by omega)) (by exact_mod_cast hl.le)
  have hTT : T X≤T n := log_le_log (by linarith) hLX
  have hLn : L n≤L X+log 2 := by
    have H := log_le_log (by exact_mod_cast (show 0<n by omega) : 0<(n:ℝ)) (show (n:ℝ)≤2*(X:ℝ) by exact_mod_cast hu)
    rw [log_mul (by norm_num) (by positivity)] at H;dsimp [L];linarith
  have hratio : a*W n≤b*W X := by
    dsimp only [W];rw [←mul_div_assoc,←mul_div_assoc]
    apply le_trans (div_le_div_of_nonneg_left (mul_nonneg ha'.le (by linarith)) hT hTT)
    rw [div_le_div_iff_of_pos_right hT]
    nlinarith only [(div_le_iff₀ (sub_pos.mpr hab)).mp hL,mul_le_mul_of_nonneg_left hLn ha'.le]
  have HH := hN n (by omega) ho
  exact (neg_le_abs ((S n:ℝ)/n)).trans (HH.trans (exp_le_exp.mpr hratio))

theorem original : Tendsto (fun X : ℕ => log (peak X)/W X) atTop (𝓝 (log 2)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨v,hv,hv'⟩ := exists_between (max_lt ha (by positivity : 0<log (2:ℝ)))
    filter_upwards [lower ((le_max_right a 0).trans_lt hv) hv',L_top.eventually_gt_atTop 0,T_top.eventually_gt_atTop 0] with X h hl ht
    have hW : 0<W X := div_pos hl ht
    have H := log_le_log (exp_pos _) h
    rw [log_exp] at H
    exact ((le_max_left a 0).trans_lt hv).trans_le ((le_div_iff₀ hW).mpr H)
  · intro b hb
    obtain ⟨v,hv,hv'⟩ := exists_between hb
    filter_upwards [upper hv,L_top.eventually_gt_atTop 0,T_top.eventually_gt_atTop 0] with X h hl ht
    have H := log_le_log (zero_lt_one.trans_le (one_le X)) h
    rw [log_exp] at H
    exact ((div_le_iff₀ (div_pos hl ht : 0<W X)).mpr H).trans_lt hv'

#print axioms original
end
end Arxiv.«2501.03234».ThetaNegativeDyadicMaximum
