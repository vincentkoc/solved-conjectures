import Green51HalfSiteTilt

/-! # A finite family of half sets rarely contains many independent marks -/

open scoped Pointwise

namespace Green51OmissionHyperplaneWindow
open Finset Green51GrowingOmissionLaw Green39WeightedSubsetAverage
open scoped Classical
variable {X : Type*} [DecidableEq X]

theorem half_tail {p : ℝ} (lo : 0≤p) (hi : p≤1) (T H : Finset X)
    (half : (T∩H).card≤(T\H).card+1) (s : ℕ) :
    expect p T (fun D => if D⊆H ∧ s≤D.card then (1:ℝ) else 0)≤2/(2:ℝ)^s := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm,←expect_scale]
  refine (avg_mono lo (sub_nonneg.mpr hi) T (f:=fun D => (2:ℝ)^s*
    (if D⊆H ∧ s≤D.card then 1 else 0)) (g:=fun D => if D⊆H then (2:ℝ)^D.card else 0) ?_).trans
      (tilt_bound lo hi T H half)
  intro D _
  by_cases yes : D⊆H ∧ s≤D.card
  · simp [yes,yes.1,pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) yes.2]
  · rw [if_neg yes,mul_zero]
    split <;> positivity

theorem family_tail {p : ℝ} (lo : 0≤p) (hi : p≤1) (T : Finset X) (H : Finset (Finset X))
    (half : ∀ B∈H, (T∩B).card≤(T\B).card+1) (s : ℕ) :
    expect p T (fun D => if (∃ B∈H,D⊆B) ∧ s≤D.card then (1:ℝ) else 0) ≤
      H.card*(2/(2:ℝ)^s) := by
  let f (B D : Finset X) : ℝ := if D⊆B ∧ s≤D.card then 1 else 0
  calc _ ≤ expect p T (fun D => ∑ B∈H, f B D) := by
            apply avg_mono lo (sub_nonneg.mpr hi)
            intro D _
            have nn (B : Finset X) : 0≤f B D := by dsimp [f]; split <;> norm_num
            split_ifs with h
            · obtain ⟨⟨B,hB,encl⟩,size⟩ := h
              calc (1:ℝ) = f B D := by simp [f,encl,size]
                   _ ≤ _ := single_le_sum (fun B _ => nn B) hB
            · exact sum_nonneg (fun B _ => nn B)
       _ = ∑ B∈H, expect p T (f B) := expect_sum ..
       _ ≤ ∑ _B∈H, 2/(2:ℝ)^s := sum_le_sum fun B hB => half_tail lo hi T B (half B hB) s
       _ = _ := by simp

end Green51OmissionHyperplaneWindow

#print axioms Green51OmissionHyperplaneWindow.half_tail
#print axioms Green51OmissionHyperplaneWindow.family_tail
