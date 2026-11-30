import Green86DilationIntervalTransfer

/-! Translation and a nonzero integral change of scale preserve the
existence of a good dilation and its sliding-interval bound. -/

namespace Green86DilationAffineSets

open Finset

def affine (A : Finset ℤ) (b d : ℤ) : Finset ℤ := A.image fun i => b+d*i

theorem injective (b : ℤ) {d : ℤ} (hd : d≠0) :
    Function.Injective (fun i : ℤ => b+d*i) := by
  intro i j eq
  exact mul_left_cancel₀ hd (add_left_cancel eq)

theorem size (A : Finset ℤ) (b : ℤ) {d : ℤ} (hd : d≠0) :
    (affine A b d).card = A.card := card_image_of_injective _ (injective b hd)

theorem exact_count (A : Finset ℤ) (b : ℤ) {d : ℤ} (hd : d≠0) (θ t : ℝ) :
    Green86.numInInterval (affine A b d) (θ/d) t =
      Green86.numInInterval A θ (t-(θ/d)*b) := by
  classical
  unfold Green86.numInInterval
  rw [size A b hd]
  unfold affine
  rw [filter_image,card_image_of_injective _ (injective b hd)]
  have d0 : (d:ℝ)≠0 := by exact_mod_cast hd
  congr 1
  apply filter_congr
  intro i hi
  have eq : (θ/d)*((b+d*i:ℤ):ℝ)-t=θ*i-(t-(θ/d)*b) := by
    push_cast; field_simp; ring
  rw [eq]

theorem transfer (A : Finset ℤ) (b : ℤ) {d : ℤ} (hd : d≠0) {T : ℝ}
    (h : ∃ θ : ℝ, ∀ t : ℝ, (Green86.numInInterval A θ t:ℝ) ≤ T) :
    ∃ θ : ℝ, ∀ t : ℝ, (Green86.numInInterval (affine A b d) θ t:ℝ) ≤ T := by
  obtain ⟨θ,ok⟩ := h
  refine ⟨θ/d,fun t => ?_⟩
  rw [exact_count A b hd]
  exact ok _

end Green86DilationAffineSets

#print axioms Green86DilationAffineSets.affine
#print axioms Green86DilationAffineSets.injective
#print axioms Green86DilationAffineSets.size
#print axioms Green86DilationAffineSets.exact_count
#print axioms Green86DilationAffineSets.transfer
