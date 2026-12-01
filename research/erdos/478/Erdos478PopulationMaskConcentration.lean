import Erdos478PopulationMaskProducts
import Erdos478TwoBranchMaskDeviation

/-! A bounded-difference estimate for explicit independent retention
weights, including functions evaluated on restrictions of a common mask. -/
namespace Erdos478.ThinnedImages
open Finset SampledRepeats
variable {α : Type*} [DecidableEq α]

def boundedSteps (V : Finset α) (f : Finset α → ℝ) (c : ℝ) : Prop :=
  ∀ J⊆V,∀ i∈V,i∉J → |f (insert i J)-f J|≤c

theorem mean_step {i : α} {V : Finset α} (fresh : i∉V) {s c : ℝ} (s0 : 0≤s) (s1 : s≤1)
    (f : Finset α → ℝ) (bound : boundedSteps (insert i V) f c) :
    |weighted V s (fun J ↦ f (insert i J))-weighted V s f|≤c := by
  rw [←mask_sub]
  have le (J : Finset α) (sub : J⊆V) := abs_le.mp (bound J (sub.trans (subset_insert _ _)) i (mem_insert_self ..) (fun h ↦ fresh (sub h)))
  apply abs_le.mpr
  constructor
  · simpa only [mask_const] using weighted_mono V s0 s1 (f:=fun _ ↦ -c) (fun J sub ↦ (le J sub).1)
  · simpa only [mask_const] using weighted_mono V s0 s1 (g:=fun _ ↦ c) (fun J sub ↦ (le J sub).2)

theorem mask_mgf (V : Finset α) {s t c : ℝ} (s0 : 0≤s) (s1 : s≤1) (scale : |t| *c≤1)
    (f : Finset α → ℝ) (bound : boundedSteps V f c) :
    weighted V s (fun J ↦ Real.exp (t*f J))≤Real.exp (t*weighted V s f+V.card*(t*c)^2) := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp [weighted,IndexRestrictions.subsetWeight]
  | insert i V fresh ih =>
    let g (J : Finset α) := f (insert i J)
    have b0 : boundedSteps V f c := fun J sub j hj nj ↦
      bound J (sub.trans (subset_insert _ _)) j (mem_insert_of_mem hj) nj
    have b1 : boundedSteps V g c := by
      intro J sub j hj nj
      have ne : j≠i := fun h ↦ fresh (h ▸ hj)
      have val := bound (insert i J) (insert_subset_insert i sub) j (mem_insert_of_mem hj) (by simpa only [mem_insert,not_or] using And.intro ne nj)
      simpa only [g,insert_comm i j] using val
    have a := ih f b0
    have b := ih g b1
    let v := (V.card:ℝ)*(t*c)^2
    have mx := centered_branch (t:=t) s0 s1 (mean_step fresh s0 s1 f bound) scale
    rw [mask_insert fresh,mask_insert fresh,card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one]
    apply (add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr s1)) (mul_le_mul_of_nonneg_left b s0)).trans
    change (1-s)*Real.exp (t*weighted V s f+v)+s*Real.exp (t*weighted V s g+v)≤_
    calc
      _ = ((1-s)*Real.exp (t*weighted V s f)+s*Real.exp (t*weighted V s g))*Real.exp v := by rw [Real.exp_add,Real.exp_add];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right mx (Real.exp_pos v).le
      _ = _ := by rw [←Real.exp_add];congr 1;dsimp [v,g];ring

end Erdos478.ThinnedImages

#print axioms Erdos478.ThinnedImages.boundedSteps
#print axioms Erdos478.ThinnedImages.mean_step
#print axioms Erdos478.ThinnedImages.mask_mgf
