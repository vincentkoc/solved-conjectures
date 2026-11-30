import Green51WalshCutDiscrepancy
import Green51SliceFourierCenter

/-! # Absolute and centered representation counts between two prescribed subsets -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51PopularLayers
namespace Green51PoissonCayleyMixing
open scoped Classical Pointwise

noncomputable def area {n : ℕ} (U V : Finset (Cube n)) : ℝ := (U.card:ℝ)*V.card/((2:ℝ)^n)^2

noncomputable def mark {n : ℕ} (A : Finset (Cube n)) (z : Cube n) := (representatives A z).card/2

noncomputable def rect_atom {n : ℕ} (A U V : Finset (Cube n)) (j : ℕ) : ℝ :=
  (∑ x∈U,∑ y∈V,atom_test j (mark A (x+y)))/((2:ℝ)^n)^2

theorem atom_discrepancy {n : ℕ} (A U V : Finset (Cube n)) (j : ℕ) (p : ℝ) :
    rect_atom A U V j-area U V*p=
      (∑ x∈U,∑ y∈V,centered_response (atom_test j) A p (x+y))/((2:ℝ)^n)^2 := by
  unfold rect_atom area centered_response response mark
  simp_rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

theorem mask_bound {n : ℕ} (U : Finset (Cube n)) (x : Cube n) :
    |if x∈U then (1:ℝ) else 0|≤1 := by split_ifs <;> norm_num

theorem restricted_sums {n : ℕ} (f : Cube n→ℝ) (U V : Finset (Cube n)) :
    (∑ x : Cube n,∑ y : Cube n,(if x∈U then (1:ℝ) else 0)*(if y∈V then (1:ℝ) else 0)*f (x+y))=
      ∑ x∈U,∑ y∈V, f (x+y) := by
  classical
  calc _ = ∑ x : Cube n,if x∈U then ∑ y∈V,f (x+y) else 0 := by
             apply sum_congr rfl;intro x _
             by_cases h : x∈U <;> simp [h,ite_mul]
       _ = _ := by simp

theorem atom_cut {n : ℕ} (A U V : Finset (Cube n)) (j : ℕ) {B p : ℝ} (hb : 0≤B)
    (bound : ∀ r, |fourier (centered_response (atom_test j) A p) r|≤B*(2:ℝ)^n) :
    |rect_atom A U V j-area U V*p|≤B := by
  let f := centered_response (atom_test j) A p
  have r := rectangle_bound f _ _ (mul_nonneg hb (by positivity)) bound (mask_bound U) (mask_bound V)
  rw [restricted_sums] at r
  rw [atom_discrepancy,abs_div,abs_of_pos (show (0:ℝ)<((2:ℝ)^n)^2 by positivity),div_le_iff₀ (by positivity)]
  calc _ ≤ _ := r
       _ = _ := by ring

end Green51PoissonCayleyMixing

#print axioms Green51PoissonCayleyMixing.area
#print axioms Green51PoissonCayleyMixing.mark
#print axioms Green51PoissonCayleyMixing.rect_atom
#print axioms Green51PoissonCayleyMixing.atom_discrepancy
#print axioms Green51PoissonCayleyMixing.mask_bound
#print axioms Green51PoissonCayleyMixing.restricted_sums
#print axioms Green51PoissonCayleyMixing.atom_cut
