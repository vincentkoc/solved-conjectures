import ThetaHardyPowerHeightFloor

/-! Integral product cutoffs for arbitrary real thresholds comparable to a fixed power. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyPowerHeightIndex

def index (p : ℕ) (y : ℝ) := ⌊(p:ℝ)/y⌋₊

theorem bounds {ι : Type*} {l : Filter ι} {p : ι → ℕ} (P : Tendsto p l atTop)
    {a b α : ℝ} (ha : 0<a) (hb : 0<b) (pos : α<1) {y : ι → ℝ}
    (lo : ∀ᶠ i in l,a*(p i:ℝ)^α≤y i) (hi : ∀ᶠ i in l,y i≤b*(p i:ℝ)^α) :
    ∀ᶠ i in l,(1/(2*b))*(p i:ℝ)^(1-α)≤ index (p i) (y i) ∧
      (index (p i) (y i):ℝ)≤(1/a)*(p i:ℝ)^(1-α) ∧
      (p i:ℝ)/(index (p i) (y i)+1:ℕ)≤y i ∧ y i≤(p i:ℝ)/index (p i) (y i) := by
  have bp : 0<1-α := sub_pos.mpr pos
  have grow := (tendsto_rpow_atTop bp).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp P)
  filter_upwards [P.eventually_gt_atTop 0,grow.eventually_gt_atTop (2*b),lo,hi] with i pi huge low high
  let H := index (p i) (y i)
  let x := (p i:ℝ)
  have xp : 0<x := Nat.cast_pos.mpr pi
  have ap : 0<x^α := rpow_pos_of_pos xp _
  have yp : 0<y i := (mul_pos ha ap).trans_le low
  change 2*b<x^(1-α) at huge
  have l : x/(b*x^α)≤x/y i := div_le_div_of_nonneg_left xp.le yp high
  have u : x/y i≤x/(a*x^α) := div_le_div_of_nonneg_left xp.le (mul_pos ha ap) low
  have eq (v : ℝ) : x/(v*x^α)=(1/v)*x^(1-α) := by rw [rpow_sub xp,rpow_one];ring
  rw [eq] at l u
  have f : (H:ℝ)≤x/y i := Nat.floor_le (div_nonneg xp.le yp.le)
  have g : x/y i<(H:ℝ)+1 := Nat.lt_floor_add_one _
  have h : 1/(2*b)*x^(1-α)≤(H:ℝ) := by
    have b1 := (div_le_iff₀ hb).mp (show x^(1-α)/b≤x/y i by simpa only [one_div,div_eq_inv_mul,mul_one] using l)
    have outer : x^(1-α)<((H:ℝ)+1)*b := by nlinarith only [b1,mul_lt_mul_of_pos_right g hb]
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    nlinarith only [outer,huge]
  have hp : (0:ℝ)<H := (mul_pos (by positivity) (rpow_pos_of_pos xp _)).trans_le h
  refine ⟨h,f.trans u,(div_le_iff₀ (by positivity)).mpr ?_,(le_div_iff₀ hp).mpr ?_⟩
  · push_cast
    nlinarith only [(div_lt_iff₀ yp).mp g]
  · simpa only [mul_comm] using (le_div_iff₀ yp).mp f

end Arxiv.«2501.03234».ThetaHardyPowerHeightIndex
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightIndex.bounds
