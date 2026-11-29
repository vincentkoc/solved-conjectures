import Erdos478UniformSparsePhases
import Erdos478SparseFactorialImages

/-! # Positive distances between small factorial classes, including cyclic returns -/
namespace Erdos478.SpacedPhases
open Finset Real
noncomputable section

/-- Every positive forward distance, including a full turn, is bounded from below. -/
theorem low_spacing {p b h m a l : ℕ} (hp : p.Prime) (hm : 0<m) (fit : b+h≤p)
    (big : 2≤h/m) (hl : 0<l) (period : l≤m) {t : ℝ}
    (first : a∈lowOffsets p b h m t) (last : (a+l)%m∈lowOffsets p b h m t) :
    let k := h/m-1
    (k:ℝ)*exp (-(2*((k:ℝ)+2)*t/k))≤l := by
  let k := h/m-1
  have pk : (0:ℝ)<k := by exact_mod_cast (show 0<k by dsimp [k];omega)
  have pl : (0:ℝ)<l := by exact_mod_cast hl
  obtain ⟨ha,e⟩ := mem_filter.mp first
  have f := (mem_filter.mp last).2
  change fullEntropy p b h m ((b+((a+l)%m))%m)≤t at f
  rw [Nat.add_mod_mod,←Nat.add_assoc] at f
  have core := two_full_classes hp hm (mem_range.mp ha) hl period fit big
  change (k:ℝ)*(log k-log l)≤(k+2:ℕ)*_ at core
  have bounds := mul_le_mul_of_nonneg_left (add_le_add e f) (by positivity : (0:ℝ)≤(k+2:ℕ))
  push_cast at core bounds
  have la : log k-log l≤2*((k:ℝ)+2)*t/k := (le_div_iff₀ pk).mpr (by linarith only [core,bounds])
  have cmp := exp_le_exp.mpr (show log k+ -(2*((k:ℝ)+2)*t/k)≤log l by linarith only [la])
  rw [exp_add,exp_log pk,exp_log pl] at cmp
  exact cmp

/-- Uniformly below the reciprocal exceptional density, every residue class has high entropy. -/
theorem all_below_power {β c : ℝ} (hb : 0≤β) (hc : 0<c) (small : c<1) :
    ∃ T : ℝ,∀ p b h m : ℕ,p.Prime → 0<m → b+h≤p → T≤(h:ℝ)/m →
      (m:ℝ)≤c*((h:ℝ)/m)^(1-2*β) →
      ∀ a<m,β*log ((h:ℝ)/m)<fullEntropy p b h m ((b+a)%m) := by
  have room : (1:ℝ)<1/c := (lt_div_iff₀ hc).mpr (by simpa using small)
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp ((tailFactor_tends_one β).eventually_lt_const room)
  refine ⟨max 4 B,fun p b h m hp hm fit large modulus => ?_⟩
  let r := (h:ℝ)/m
  have size : 4≤r := (le_max_left ..).trans large
  have pr : 0<r := by linarith
  have den : 0<r-2 := by linarith
  have pos : 0≤tailFactor β r*r^(2*β-1) :=
    mul_nonneg (mul_nonneg (div_pos pr den).le (exp_pos _).le) (rpow_pos_of_pos pr _).le
  have cf := (lt_div_iff₀ hc).mp (hB r ((le_max_right ..).trans large))
  apply every_class hp hm fit hb size
  change m*(tailFactor β r*r^(2*β-1))<1
  calc
    _ ≤ (c*r^(1-2*β))*(tailFactor β r*r^(2*β-1)) := mul_le_mul_of_nonneg_right modulus pos
    _ = tailFactor β r*c := by
      rw [show 1-2*β= -(2*β-1) by ring,rpow_neg pr.le]
      field_simp [(rpow_pos_of_pos pr (2*β-1)).ne']
    _ < _ := cf

/-- Integer count for the host's actual positive-index residue images. -/
theorem canonical_small_images {p m : ℕ} (hp : p.Prime) (hm : 0<m) (M : ℕ) :
    ((range m).filter fun a =>
      (((Ico 1 p).filter (fun n => n%m=(1+a)%m)).image (fun n => n.factorial%p)).card≤M).card *
      ((p-1)/m-1) ≤ m*M^2 := by
  have fit : 1+(p-1)=p := by have := hp.two_le;omega
  simpa only [residues,fit] using small_image_count (b:=1) hp hm fit.le M

#print axioms low_spacing
#print axioms all_below_power
#print axioms canonical_small_images
end
end Erdos478.SpacedPhases
