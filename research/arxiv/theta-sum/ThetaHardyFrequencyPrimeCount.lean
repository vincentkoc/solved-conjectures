import ThetaHardyDampingPrimeSupply
import ThetaHardyFrequencyWindow

/-! Cardinality and relative size of the entire prime interval at a given Fourier frequency. -/
noncomputable section
open Real Filter Topology Finset
namespace Arxiv.«2501.03234».ThetaHardyFrequencyPrimeCount
open ThetaHardyDampingPrimeSupply ThetaHardyFrequencyWindow ThetaHardyOrbitDisplacement

def count (d t : ℝ) := (band (radius d t)).card

theorem sharp : ∀ᶠ x : ℕ in atTop,2*log 2*(x:ℝ)≤((band x).card:ℝ)*log ((8*x:ℕ):ℝ) := by
  have tend : Tendsto (fun x : ℕ => 8*x) atTop atTop :=
    tendsto_atTop_mono (fun x => by change x≤8*x;omega) tendsto_id
  filter_upwards [tend.eventually theta_lower] with x low
  have u := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg x (α:=ℝ))
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at u
  have h := separate x
  push_cast at low h u ⊢
  linarith only [low,u,h]

lemma cap (x : ℕ) : (band x).card≤8*x+1 := by
  have sub : band x⊆range (8*x+1) := fun p hp => mem_range.mpr
    (Nat.lt_succ_of_le (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1)
  simpa using card_le_card sub

lemma radius_bounds {d t : ℝ} (hd : 0<d) (ht : 1≤t) :
    t^((1+d)⁻¹)≤(radius d t:ℝ) ∧ (radius d t:ℝ)≤(1+(2*budget d)^((1+d)⁻¹))*t^((1+d)⁻¹) := by
  let a := (1+d)⁻¹
  have ap : 0≤a := inv_nonneg.mpr (by linarith)
  have b : 1≤2*budget d := by linarith only [two_le d]
  have tp : 0≤t := by linarith
  have r := rpow_le_rpow tp (le_mul_of_one_le_left tp b) ap
  have e : (2*budget d*t)^a=(2*budget d)^a*t^a := Real.mul_rpow (by linarith) tp
  have ceil := Nat.ceil_lt_add_one (rpow_nonneg (mul_nonneg (show 0≤2*budget d by linarith) tp) a)
  have big := one_le_rpow ht ap
  refine ⟨r.trans (Nat.le_ceil _),?_⟩
  change (⌈(2*budget d*t)^a⌉₊:ℝ)≤(1+(2*budget d)^a)*t^a
  linarith only [ceil,e,big]

theorem upper {d : ℝ} (hd : 0<d) : ∃ B : ℝ,0<B ∧ ∀ᶠ t : ℝ in atTop,
    (count d t:ℝ)≤B*t^((1+d)⁻¹) := by
  let A := 1+(2*budget d)^((1+d)⁻¹)
  have bp : 0<2*budget d := by linarith only [two_le d]
  have Ap : 0<A := by dsimp [A];positivity
  refine ⟨8*A+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have h : (count d t:ℝ)≤8*(radius d t:ℝ)+1 := by exact_mod_cast cap (radius d t)
  have e := (radius_bounds hd ht).2
  change (radius d t:ℝ)≤A*_ at e
  have r := one_le_rpow ht (inv_nonneg.mpr (by linarith : 0≤1+d))
  nlinarith only [h,e,r]

theorem relative {d : ℝ} (hd : 0<d) : Tendsto (fun t => (count d t:ℝ)/t) atTop (𝓝 0) := by
  obtain ⟨B,Bp,hB⟩ := upper hd
  let a := (1+d)⁻¹
  have less : a<1 := (inv_lt_one₀ (by linarith : 0<1+d)).mpr (by linarith)
  have lim := (tendsto_rpow_neg_atTop (sub_pos.mpr less)).const_mul B
  rw [mul_zero] at lim
  apply squeeze_zero' _ _ lim
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using div_nonneg (Nat.cast_nonneg _) ht.le
  · filter_upwards [hB,eventually_gt_atTop (0:ℝ)] with t h ht
    apply (div_le_div_of_nonneg_right h ht.le).trans_eq
    rw [show -(1-a)=a-1 by ring,Real.rpow_sub ht,Real.rpow_one]
    ring

#print axioms sharp
#print axioms relative
end Arxiv.«2501.03234».ThetaHardyFrequencyPrimeCount
