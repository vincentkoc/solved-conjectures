import Green94GapEscapeCosts
import Green94DyadicGapEntropy

/-! Explicit finite-scale loss of centers in a closed interval with countably
many open gaps. Both orientations use the same gap charge. -/

open Set MeasureTheory Filter Topology Green94GapEscapeCosts Green94DyadicGapEntropy

namespace Green94DyadicGapUnion

noncomputable def shift (a : ℝ) (n : ℕ) := a*(1/2:ℝ)^n

theorem shift_limit (a : ℝ) : Tendsto (shift a) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => a*(1/2:ℝ)^n) atTop (𝓝 0)
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).const_mul a

theorem shift_step (a : ℝ) (n : ℕ) : |shift a n-shift a (n+1)|=step |a| n := by
  have eq : shift a n-shift a (n+1)=a*((1/2:ℝ)^n/2) := by simp only [shift,pow_succ]; ring
  rw [eq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^n/2)]
  unfold step
  ring

theorem single_damage (u l a : ℝ) (hl : 0 ≤ l) :
    volume (damage u l (shift a)) ≤ ENNReal.ofReal (cost |a| l) := by
  have h := measure_damage u l (shift_limit a)
  simp only [shift_step] at h
  simpa only [cost,ENNReal.ofReal_tsum_of_nonneg (fun n => le_min hl (by dsimp [step]; positivity))
    (summable_cost (abs_nonneg a) hl)] using h

def band (a : ℝ) : Set ℝ := if 0 ≤ a then Icc (1-|a|) 1 else Icc 0 |a|

theorem band_measure (a : ℝ) : volume (band a)=ENNReal.ofReal |a| := by
  unfold band
  split <;> simp [Real.volume_Icc]

theorem band_mem {a x : ℝ} {n : ℕ} (hx : x ∈ Icc (0:ℝ) 1)
    (outside : x+shift a n ∉ Icc (0:ℝ) 1) : x ∈ band a := by
  have hpos : 0 ≤ (1/2:ℝ)^n := by positivity
  have hle : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  change ¬ (0 ≤ x+a*(1/2:ℝ)^n ∧ x+a*(1/2:ℝ)^n ≤ 1) at outside
  rcases hx with ⟨xl,xr⟩
  by_cases ha : 0 ≤ a
  · rw [band,if_pos ha,abs_of_nonneg ha]
    have s1 := mul_nonneg ha hpos
    have s2 := mul_le_of_le_one_right ha hle
    constructor <;> grind
  · rw [band,if_neg ha,abs_of_neg (lt_of_not_ge ha)]
    have s1 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) hpos
    have s2 := mul_le_mul_of_nonpos_left hle (le_of_not_ge ha)
    constructor <;> grind

def remaining {ι : Type*} (u l : ι → ℝ) : Set ℝ :=
  Icc 0 1 \ ⋃ j, Ioo (u j) (u j+l j)

def centers (K : Set ℝ) (a : ℝ) : Set ℝ := {x ∈ K | ∀ n, x+shift a n ∈ K}

theorem cover_loss {ι : Type*} (u l : ι → ℝ) (a : ℝ) :
    remaining u l \ centers (remaining u l) a ⊆ band a ∪ ⋃ j, damage (u j) (l j) (shift a) := by
  intro x hx
  obtain ⟨hk,hbad⟩ := hx
  have hit : ∃ n,x+shift a n ∉ remaining u l := by
    by_contra! allgood
    exact hbad ⟨hk,allgood⟩
  obtain ⟨n,hn⟩ := hit
  by_cases inside : x+shift a n ∈ Icc (0:ℝ) 1
  · have holes : x+shift a n ∈ ⋃ j,Ioo (u j) (u j+l j) := by
      by_contra h
      exact hn ⟨inside,h⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp holes
    exact Or.inr (mem_iUnion.mpr ⟨j,fun h => hk.2 (mem_iUnion.mpr ⟨j,h⟩),n,hj⟩)
  · exact Or.inl (band_mem hk.1 inside)

theorem loss_bound {ι : Type*} [Countable ι] (u l : ι → ℝ) (hl : ∀ j, 0 ≤ l j) (a : ℝ) :
    volume (remaining u l \ centers (remaining u l) a) ≤
      ENNReal.ofReal |a| + ∑' j,ENNReal.ofReal (cost |a| (l j)) := by
  calc
    _ ≤ volume (band a ∪ ⋃ j,damage (u j) (l j) (shift a)) := measure_mono (cover_loss u l a)
    _ ≤ volume (band a)+volume (⋃ j,damage (u j) (l j) (shift a)) := measure_union_le _ _
    _ ≤ _ := by rw [band_measure]; exact add_le_add_right ((measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum (fun j => single_damage (u j) (l j) a (hl j)))) _

end Green94DyadicGapUnion
