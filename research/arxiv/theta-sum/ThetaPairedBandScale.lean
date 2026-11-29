import ThetaPairedRowMass

/-! The explicit radial band and the size of its common main term. -/
noncomputable section
open Finset Filter Real Topology
namespace Arxiv.«2501.03234».ThetaPairedBandScale
open ThetaPairedRowBand ThetaOddTotientMass ThetaRowLabelPacking ThetaRowVariationLower

def outer (p : ℕ) := 2*root p+1
def inner (p : ℕ) := ⌊(p : ℝ)^(1/16 : ℝ)⌋₊

lemma admissible : ∀ᶠ p : ℕ in atTop, 0< inner p ∧ 16*(cap (outer p))^2 ≤ p := by
  have h (a : ℝ) (ha : 0<a) : Tendsto (fun p : ℕ => ⌊(p : ℝ)^a⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  filter_upwards [(h _ (by norm_num : 0<(1:ℝ)/8)).eventually_ge_atTop 324,
    (h _ (by norm_num : 0<(1:ℝ)/16)).eventually_ge_atTop 1] with p hp hq
  exact ⟨hq,root_cap hp⟩

lemma radial (L M : ℕ) :
    (harmonic L : ℝ)-(harmonic M : ℝ) ≤ ∑ n ∈ Ico M (2*L+1), 1/(n : ℝ) := by
  let f (n : ℕ) := 1/(n : ℝ)
  let A := Icc 1 L
  have ha : (∑ n ∈ A, f n)=(harmonic L : ℝ) := by
    simp [A,f,harmonic_eq_sum_Icc,one_div]
  have he := sum_filter_add_sum_filter_not A (fun n => n≤M) f
  have h₁ : ∑ n ∈ A.filter (fun n => n≤M), f n ≤ (harmonic M : ℝ) :=
    harmonic_bound (fun _ hn => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)
  have h₂ : ∑ n ∈ A.filter (fun n => ¬n≤M), f n ≤ ∑ n ∈ Ico M (2*L+1), f n := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by unfold f; positivity)
    intro n hn
    obtain ⟨hn,hM⟩ := mem_filter.mp hn
    have h := mem_Icc.mp hn
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  change _ ≤ ∑ n ∈ Ico M (2*L+1), f n
  linarith only [ha,he,h₁,h₂]

theorem common_lower : ∀ᶠ p : ℕ in atTop,
    (p : ℝ)*(log p)^2/8192 ≤ mainTerm p (outer p) (inner p) := by
  have hlo := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [admissible,hlo.eventually_ge_atTop 64,eventually_ge_atTop 1] with p had hlog hpos
  change 64 ≤ log p at hlog
  have hpr : (0 : ℝ)<p := Nat.cast_pos.mpr hpos
  have hM : (0 : ℝ)< inner p := Nat.cast_pos.mpr had.1
  have hf : (inner p : ℝ) ≤ (p : ℝ)^(1/16 : ℝ) := Nat.floor_le (by positivity)
  have hl := log_le_log hM hf
  rw [log_rpow hpr] at hl
  have hh := harmonic_le_one_add_log (inner p)
  have hr := log_root hpos
  have hw := weight_lower (root p)
  have hd := radial (root p) (inner p)
  have hl₁ : log p/64 ≤ ∑ b ∈ denoms (outer p), phiWeight b := by
    change _ ≤ ∑ b ∈ denoms (2*root p+1), phiWeight b
    linarith only [hw,hr,hlog]
  have hl₂ : log p/32 ≤ ∑ n ∈ Ico (inner p) (outer p), 1/(n : ℝ) := by
    change _ ≤ ∑ n ∈ Ico (inner p) (2*root p+1), 1/(n : ℝ)
    linarith only [hd,hr,hl,hh,hlog]
  have hprod := mul_le_mul hl₁ hl₂ (by linarith only [hlog] : 0 ≤ log p/32)
    ((by linarith only [hlog] : 0 ≤ log p/64).trans hl₁)
  have h := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (p : ℝ)/4 by positivity)
  unfold mainTerm
  linarith only [h]

#print axioms radial
#print axioms admissible
#print axioms common_lower
end Arxiv.«2501.03234».ThetaPairedBandScale
