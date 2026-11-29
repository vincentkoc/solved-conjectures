import ThetaHardyThresholdSandwich
import ThetaHyperbolaDilation

/-! Product windows with vanishing relative width for the actual large Hardy rows. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyThresholdWindows
open ThetaHardyExtremeCutoff ThetaHardyThresholdSandwich ThetaHyperbolaDilation

def error (p H : ℕ) : ℝ := (cost p:ℝ)*H/p
def innerCap (p H : ℕ) := ⌊(H:ℝ)/(1+2*error p H)⌋₊
def outerCap (p H : ℕ) := ⌊(H:ℝ)/(1-error p H)⌋₊

lemma floor_limit {ι : Type*} {l : Filter ι} {H : ι → ℕ} {a : ι → ℝ}
    (hH : Tendsto H l atTop) (h : Tendsto (fun i => a i/H i) l (𝓝 1))
    (hpos : ∀ᶠ i in l,0≤a i) : Tendsto (fun i => (⌊a i⌋₊:ℝ)/H i) l (𝓝 1) := by
  have z := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hH)
  have low := h.sub z
  rw [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low h
  · filter_upwards [hH.eventually_gt_atTop 0] with i hi
    dsimp only [Function.comp_apply]
    rw [←sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [Nat.lt_floor_add_one (a i)]
  · filter_upwards [hpos] with i hi
    exact div_le_div_of_nonneg_right (Nat.floor_le hi) (Nat.cast_nonneg _)

variable {ι : Type*} {l : Filter ι} {p H : ι → ℕ}

lemma small_error (hp : ∀ᶠ i in l,(p i).Prime)
    (h : Tendsto (fun i => (H i:ℝ)/(p i).sqrt) l (𝓝 0)) :
    Tendsto (fun i => error (p i) (H i)) l (𝓝 0) := by
  have z := h.const_mul 6
  rw [mul_zero] at z
  apply squeeze_zero' (Eventually.of_forall fun i => by unfold error;positivity) _ z
  filter_upwards [hp] with i pi
  have ps : 0<(p i).sqrt := Nat.sqrt_pos.mpr pi.pos
  have Hp : (0:ℝ)<p i := Nat.cast_pos.mpr pi.pos
  have Sp : (0:ℝ)<(p i).sqrt := Nat.cast_pos.mpr ps
  have sq : ((p i).sqrt:ℝ)*(p i).sqrt≤p i := by exact_mod_cast Nat.sqrt_le (p i)
  have C : (cost (p i):ℝ)≤6*(p i).sqrt := by
    unfold cost
    push_cast
    have h1 : (1:ℝ)≤(p i).sqrt := by exact_mod_cast ps
    linarith
  have u : (cost (p i):ℝ)*(p i).sqrt≤6*(p i) := by nlinarith only [mul_le_mul_of_nonneg_right C Sp.le,sq]
  rw [error,←mul_div_assoc,div_le_div_iff₀ Hp Sp]
  nlinarith only [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (H i))]

theorem ratios (hH : Tendsto H l atTop) (hp : ∀ᶠ i in l,(p i).Prime)
    (h : Tendsto (fun i => (H i:ℝ)/(p i).sqrt) l (𝓝 0)) :
    Tendsto (fun i => (innerCap (p i) (H i):ℝ)/H i) l (𝓝 1) ∧
    Tendsto (fun i => (outerCap (p i) (H i):ℝ)/H i) l (𝓝 1) := by
  have e := small_error hp h
  have h1 := (tendsto_const_nhds (x:=(1:ℝ))).add (e.const_mul 2)
  have h2 := (tendsto_const_nhds (x:=(1:ℝ))).sub e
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

#print axioms small_error
#print axioms ratios
end Arxiv.«2501.03234».ThetaHardyThresholdWindows
