import Erdos478FiniteMaskTailBounds
import Erdos478SingleIndexScoreChanges

/-! From a single retained subset estimate the image size of the
original label map. Both the score and every parameter are explicit. -/
namespace Erdos478.ThinnedImages
open Finset SampledRepeats
open scoped Classical
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
theorem chance_mono (V : Finset α) {s : ℝ} (s0 : 0≤s) (s1 : s≤1) {P Q : Finset α → Prop}
    (sub : ∀ J⊆V,P J → Q J) : chance V s P≤chance V s Q := by
  apply weighted_mono V s0 s1
  intro J hJ
  split_ifs <;> first | exact False.elim (by tauto) | norm_num

theorem single_mask_bound (V : Finset α) (f : α → β) {k : ℕ} (pos : 0<k) (m : ℕ) {s δ : ℝ}
    (sp : 0<s) (s1 : s≤1) (d0 : 0≤δ) (d1 : δ≤1) (enough : ((2*k*m:ℕ):ℝ)*(1-mesh k)≤s) :
    chance V s (fun J ↦ V.card*((1/2:ℝ)^m+δ)≤|estimate f (cutoff k m) (mesh k) s J-(V.image f).card|)
      ≤2*Real.exp (-(V.card:ℝ)*δ^2/(4*(3^(2*k*m))^2)) := by
  let g := estimate f (cutoff k m) (mesh k) s
  have mean := bias V f sp.ne' pos m
  have small : |weighted V s g-(V.image f).card|≤V.card*(1/2:ℝ)^m :=
    mean.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_image_le) (by positivity))
  apply (chance_mono V sp.le s1 (Q:=fun J ↦ V.card*δ≤|g J-weighted V s g|) ?_).trans
    (absolute_tail V sp.le s1 (one_le_pow₀ (by norm_num : (1:ℝ)≤3)) d0 d1 g (cutoff_steps V f pos m sp enough))
  intro J _ h
  change V.card*((1/2:ℝ)^m+δ)≤|g J-(V.image f).card| at h
  have tri := abs_sub_le (g J) (weighted V s g) ((V.image f).card:ℝ)
  linarith

noncomputable def sampleRate (m : ℕ) : ℝ := (m:ℝ)⁻¹
noncomputable def tolerance (m : ℕ) : ℝ := 2*(1/2:ℝ)^m
def noiseScale (m : ℕ) : ℕ := 2^(20*m^3)
noncomputable def sparseScore (m : ℕ) (f : α → β) :=
  estimate f (cutoff (2*m^2) m) (mesh (2*m^2)) (sampleRate m)

theorem schedule_enough {m : ℕ} (hm : 0<m) :
    ((2*(2*m^2)*m:ℕ):ℝ)*(1-mesh (2*m^2))≤sampleRate m := by
  unfold mesh sampleRate
  push_cast
  have h : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  field_simp
  ring_nf
  norm_num

theorem schedule_noise {m : ℕ} (hm : 0<m) :
    4*(3^(2*(2*m^2)*m):ℝ)^2*(4:ℝ)^m≤noiseScale m := by
  have lim : (2+4*(2*(2*m^2)*m)+2*m)≤20*m^3 := by
    have h := Nat.succ_le_of_lt hm
    nlinarith [Nat.mul_self_le_mul_self h,Nat.mul_le_mul_left m (Nat.mul_self_le_mul_self h)]
  have h3 : (3:ℝ)^(2*(2*m^2)*m)≤(2^2:ℝ)^(2*(2*m^2)*m) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ ≤ 4*((2^2:ℝ)^(2*(2*m^2)*m))^2*(4:ℝ)^m := by gcongr
    _ = (2:ℝ)^(2+4*(2*(2*m^2)*m)+2*m) := by
      rw [show (4:ℝ)=2^2 by norm_num]
      simp only [←pow_mul,←pow_add]
      congr 1
      ring
    _ ≤ _ := by unfold noiseScale;push_cast;exact pow_le_pow_right₀ (by norm_num) lim

theorem sparse_failure (V : Finset α) (f : α → β) {m : ℕ} (hm : 0<m) :
    chance V (sampleRate m) (fun J ↦ V.card*tolerance m≤|sparseScore m f J-(V.image f).card|)
      ≤2*Real.exp (-(V.card:ℝ)/noiseScale m) := by
  have m1 : 1≤(m:ℝ) := by exact_mod_cast hm
  have sp : 0<sampleRate m := inv_pos.mpr (by positivity)
  have s1 : sampleRate m≤1 := (inv_le_one₀ (by positivity)).mpr m1
  have core := single_mask_bound V f (by positivity : 0<2*m^2) m sp s1
    (by positivity : 0≤(1/2:ℝ)^m) (pow_le_one₀ (by norm_num) (by norm_num)) (schedule_enough hm)
  have scale := schedule_noise hm
  change chance V _ (fun J ↦ V.card*(2*(1/2:ℝ)^m)≤|estimate f _ _ _ J-(V.image f).card|)≤_
  rw [two_mul]
  apply core.trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have id : ((1/2:ℝ)^m)^2=(4^m:ℝ)⁻¹ := by
    calc
      _ = ((1/2:ℝ)^2)^m := by rw [←pow_mul,←pow_mul,Nat.mul_comm m]
      _ = _ := by rw [←inv_pow];norm_num
  rw [id]
  have le : 1/(noiseScale m:ℝ)≤1/(4*(3^(2*(2*m^2)*m):ℝ)^2*4^m) := one_div_le_one_div_of_le (by positivity) scale
  calc
    _ = -(V.card:ℝ)*(1/(4*(3^(2*(2*m^2)*m):ℝ)^2*4^m)) := by ring
    _ ≤ -(V.card:ℝ)*(1/(noiseScale m:ℝ)) := mul_le_mul_of_nonpos_left le (neg_nonpos.mpr (by positivity))
    _ = _ := by ring

end Erdos478.ThinnedImages

#print axioms Erdos478.ThinnedImages.chance_mono
#print axioms Erdos478.ThinnedImages.single_mask_bound
#print axioms Erdos478.ThinnedImages.sampleRate
#print axioms Erdos478.ThinnedImages.tolerance
#print axioms Erdos478.ThinnedImages.noiseScale
#print axioms Erdos478.ThinnedImages.sparseScore
#print axioms Erdos478.ThinnedImages.schedule_enough
#print axioms Erdos478.ThinnedImages.schedule_noise
#print axioms Erdos478.ThinnedImages.sparse_failure
