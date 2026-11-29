import Erdos478EndpointRootUnits

/-! Bounds for the short factors left when the two endpoints are close. -/
namespace Erdos478.EndpointSpacing
open Finset Polynomial LocalSpacing
noncomputable section

theorem endpoint_difference_sizes {k l t r : ℕ} (ht : t≤r)
    (left : k≤t+l+r) (right : t+l≤k+r) :
    (segment 0 k \ segment t l).card≤2*r ∧
      (segment t l \ segment 0 k).card≤r := by
  have a : segment 0 k \ segment t l ⊆ Ico 1 (t+1) ∪ Ico (t+l+1) (k+1) := by
    intro j
    simp only [segment,zero_add,mem_sdiff,mem_Ico,mem_union]
    omega
  have b : segment t l \ segment 0 k ⊆ Ico (k+1) (t+l+1) := by
    intro j
    simp only [segment,zero_add,mem_sdiff,mem_Ico]
    omega
  have aa := (card_le_card a).trans (card_union_le ..)
  have bb := card_le_card b
  simp only [Nat.card_Ico] at aa bb
  omega

private theorem radius {k h j : ℕ} (hk : 0<k) (kh : k≤h) (jh : j≤h) {z : ℂ}
    (hz : (translatedGap ℂ k k).IsRoot z) : ‖z+(j:ℂ)‖≤(h:ℝ)+1 := by
  obtain ⟨a,ak,ha⟩ := root_near_centre hk le_rfl hz
  have aa : (a:ℝ)≤h := by exact_mod_cast ak.trans kh
  have jj : (j:ℝ)≤h := by exact_mod_cast jh
  have diff : ‖(j:ℂ)-a‖≤(h:ℝ) := by
    rw [show (j:ℂ)-a=(((j:ℝ)-a:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) a]
  calc
    ‖z+(j:ℂ)‖ = ‖(z+a)+((j:ℂ)-a)‖ := by congr 1;ring
    _ ≤ _ := (norm_add_le ..).trans (by linarith)

theorem short_factor_bound {k h d : ℕ} (hk : 0<k) (kh : k≤h) (U : Finset ℕ)
    (size : U.card≤d) (top : ∀ j∈U,j≤h) {z : ℂ}
    (hz : (translatedGap ℂ k k).IsRoot z) :
    ‖∏ j∈U,(z+(j:ℂ))‖≤((h:ℝ)+1)^d := by
  rw [norm_prod]
  calc
    _ ≤ ∏ _j∈U, ((h:ℝ)+1) := prod_le_prod (fun _ _ => norm_nonneg _)
      (fun j hj => radius hk kh (top j hj) hz)
    _ ≤ _ := by rw [prod_const];exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) h]) size

#print axioms endpoint_difference_sizes
#print axioms short_factor_bound
end
end Erdos478.EndpointSpacing
