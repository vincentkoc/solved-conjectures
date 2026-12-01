import Erdos133InternalWalkSurplus

/-! A subset with at least t internal closed neighbors on average and at
most t(t+1)/2 internally reachable endpoints has an explicit density
bound. All edges outside the subset are unrestricted. -/

open Finset Erdos133WalkDefectNorm Erdos133CutMixing Erdos133InternalWalkSurplus

namespace Erdos133AbelianCapacity

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem density_bound (W : V → V → ℝ) (D : ℝ) (symm : ∀ i j,W i j=W j i)
    (nonneg : ∀ i j,0 ≤ W i j) (row : ∀ i,∑ j,W i j=D)
    (covers : ∀ i j,1 ≤ square W i j) (U : Finset V) (hu : U.Nonempty)
    (π t : ℝ) (mass : π*Fintype.card V=U.card) (ht : 0 ≤ t)
    (inside : U.card*t ≤ ∑ i∈U,act W (mark U) i) (T : V → Finset V)
    (sizes : ∀ i∈U,((T i).card:ℝ) ≤ t*(t+1)/2)
    (support : ∀ i∈U,∀ j∈U,j∉T i → internal W U i j=0) :
    π*D ≤ 1+(Real.sqrt 2+1-π)*Real.sqrt (D^2-Fintype.card V) := by
  let δ : ℝ := D^2-Fintype.card V
  have hd : 0 ≤ δ := by
    obtain ⟨i,_⟩ := hu
    rw [show δ=_ from (defect_rows W D row i).symm]
    exact sum_nonneg (fun j _ => sub_nonneg.mpr (covers i j))
  have pos : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr hu
  let a := (∑ i∈U,act W (mark U) i)/(U.card:ℝ)
  have mass_a : (U.card:ℝ)*a=(∑ i∈U,act W (mark U) i) := by dsimp [a]; field_simp
  have ta : t ≤ a := by
    rw [← mass_a] at inside
    exact le_of_mul_le_mul_left inside pos
  have h := average_loss W D symm nonneg row covers U T _ sizes support
  rw [←mass_a,mul_pow] at h
  have aa : a^2 ≤ δ+t*(t+1)/2 := (le_of_mul_le_mul_left h (sq_pos_of_pos pos))
  have monot : t*(t+1)≤a*(a+1) := mul_le_mul ta (by linarith) (by linarith) (ht.trans ta)
  have cap : a ≤ 1+Real.sqrt 2*Real.sqrt δ := by
    by_contra! contra
    have r0 : 0 ≤ Real.sqrt 2*Real.sqrt δ := by positivity
    have r2 : (Real.sqrt 2*Real.sqrt δ)^2=2*δ := by
      rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt hd]
    nlinarith only [aa,monot,r2,r0,contra,mul_pos (sub_pos.mpr contra)
      (by linarith : 0<a+Real.sqrt 2*Real.sqrt δ)]
  have cut := internal_lower W D symm row covers U π mass hd
  rw [← mass_a] at cut
  have cut' : π*D ≤ a+(1-π)*Real.sqrt δ := by
    apply le_of_mul_le_mul_left (a:=(U.card:ℝ)) _ pos
    calc
      _ = (U.card:ℝ)*π*D := by ring
      _ ≤ _ := cut
      _ = _ := by ring
  change π*D ≤ 1+(Real.sqrt 2+1-π)*Real.sqrt δ
  linarith

end Erdos133AbelianCapacity
