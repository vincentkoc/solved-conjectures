import Green51FullMatchingStars

/-! # When a shared parity coordinate loses occupancy -/

open scoped Pointwise

open Finset Green51SixBlocks Green51PartialMatchings
open scoped BigOperators
namespace Green51SharedMarkStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Special (H : ι → Finset Edge) : Prop :=
  ∃ i j, i≠j ∧ (H i).Nonempty ∧ (H j).Nonempty ∧
    (FullStar (H i) ∨ FullStar (H j)) ∧ (∀ b,b≠i → b≠j → H b=∅)

private theorem small_bias (H : Finset Edge) (h : H.Nonempty) : |bias H| ≤ 5/7 := by
  obtain ⟨lo,hi⟩ := bias_bounds H h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem three_marks (H : ι → Finset Edge) {i j k : ι} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (hi : (H i).Nonempty) (hj : (H j).Nonempty) (hk : (H k).Nonempty) :
    |∏ b,bias (H b)| ≤ (5/7:ℚ)^3 := by
  classical
  let f (u b : ι) : ℚ := if b=u then 5/7 else 1
  have point (b : ι) : |bias (H b)| ≤ f i b * f j b * f k b := by
    by_cases a : b=i
    · subst b
      simpa [f,ij,ik] using small_bias _ hi
    by_cases b' : b=j
    · subst b
      simpa [f,ij.symm,jk] using small_bias _ hj
    by_cases c : b=k
    · subst b
      simpa [f,ik.symm,jk.symm] using small_bias _ hk
    simp only [f,if_neg a,if_neg b',if_neg c,one_mul]
    by_cases hit : (H b).Nonempty
    · linarith [small_bias _ hit]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hit,bias_empty,abs_one]
  calc
    |∏ b,bias (H b)| = ∏ b,|bias (H b)| := Finset.abs_prod _ _
    _ ≤ ∏ b,f i b*f j b*f k b := prod_le_prod (fun _ _ => abs_nonneg _) (fun b _ => point b)
    _ = _ := by
      rw [prod_mul_distrib,prod_mul_distrib]
      simp only [f,prod_ite_eq',mem_univ,if_true]
      norm_num

theorem two_nonstars (H : ι → Finset Edge) {i j : ι} (ij : i≠j)
    (hi : (H i).Nonempty) (hj : (H j).Nonempty) (ni : ¬FullStar (H i)) (nj : ¬FullStar (H j))
    (others : ∀ b,b≠i → b≠j → H b=∅) :
    -(3/7:ℚ) ≤ ∏ b,bias (H b) := by
  classical
  have singleton : (∏ b∈univ.erase i,bias (H b))=bias (H j) :=
    prod_eq_single j (fun b hb ne => by
      rw [others b (mem_erase.mp hb).1 ne,bias_empty]) (by simp [ij.symm])
  rw [←mul_prod_erase univ _ (mem_univ i),singleton]
  have xi := strict_bias _ ni
  have yj := strict_bias _ nj
  have xi' := (bias_bounds _ hi).2
  have yj' := (bias_bounds _ hj).2
  rcases le_total 0 (bias (H j)) with h|h
  · linarith [mul_le_mul_of_nonneg_right xi h]
  · linarith [mul_le_mul_of_nonpos_right xi' h]

theorem nonspecial_product (H : ι → Finset Edge) {i j : ι} (ij : i≠j)
    (hi : (H i).Nonempty) (hj : (H j).Nonempty) (notSpecial : ¬ Special H) :
    -(3/7:ℚ) ≤ ∏ b,bias (H b) := by
  classical
  by_cases others : ∀ b,b≠i → b≠j → H b=∅
  · have neither : ¬(FullStar (H i) ∨ FullStar (H j)) :=
      fun yes => notSpecial ⟨i,j,ij,hi,hj,yes,others⟩
    exact two_nonstars H ij hi hj (fun h => neither (.inl h)) (fun h => neither (.inr h)) others
  · push_neg at others
    obtain ⟨k,ki,kj,hk⟩ := others
    have bound := (abs_le.mp (three_marks H ij ki.symm kj.symm hi hj
      hk)).1
    linarith

end Green51SharedMarkStability

#print axioms Green51SharedMarkStability.three_marks
#print axioms Green51SharedMarkStability.two_nonstars
#print axioms Green51SharedMarkStability.nonspecial_product
