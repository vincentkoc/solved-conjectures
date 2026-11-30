import DiophantineBranchGrowth

/-! # Uniform geometric bounds for the Pell branches -/

namespace DiophantineTuple.RegularDescent

theorem branch_envelope {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hr : IsSquare (a*b+1)) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ 1 ∧ 1 ≤ B ∧ ∀ e : ℕ, Compatible a b e → ∀ k : ℕ,
      A*multiplier a b^k ≤ ((regularExtension a b)^[k] e:ℝ)+1 ∧
      ((regularExtension a b)^[k] e:ℝ)+1 ≤ ((e:ℝ)+B)*multiplier a b^k := by
  let L := multiplier a b
  let H : ℝ := ↑(a+b)
  let A := min 1 (H/(L-1))
  let B := max 1 ((H+L)/(L-1))
  have hL : 1 < L := multiplier_gt_one ha hb
  have hD : 0 < L-1 := by linarith
  have hH : 0 < H := by dsimp [H]; positivity
  have hA : 0 < A := lt_min zero_lt_one (div_pos hH hD)
  have hA1 : A ≤ 1 := min_le_left _ _
  have hB1 : 1 ≤ B := le_max_left _ _
  have hAm : A*(L-1) ≤ H := (le_div_iff₀ hD).mp (min_le_right _ _)
  have hBm : H+L ≤ B*(L-1) := (div_le_iff₀ hD).mp (le_max_right _ _)
  refine ⟨A,B,hA,hA1,hB1,?_⟩
  intro e he k
  let x := fun i : ℕ => (regularExtension a b)^[i] e
  have hx (i : ℕ) : Compatible a b (x i) := by
    induction i with
    | zero => exact he
    | succ i ih =>
      change Compatible a b ((regularExtension a b)^[i+1] e)
      rw [Function.iterate_succ_apply']
      exact compatible_regular hr ih
  have hg (i : ℕ) : A*L^i ≤ (x i:ℝ)+A ∧ (x i:ℝ)+B ≤ ((e:ℝ)+B)*L^i := by
    induction i with
    | zero =>
      change A*L^0 ≤ (e:ℝ)+A ∧ (e:ℝ)+B ≤ ((e:ℝ)+B)*L^0
      simp
    | succ i ih =>
      have hstep := affine_step ha hb hr (hx i)
      have hi : x (i+1)=regularExtension a b (x i) := Function.iterate_succ_apply' _ _ _
      change L * (x i:ℝ) + H ≤ (regularExtension a b (x i):ℝ) ∧
        (regularExtension a b (x i):ℝ) ≤ L * (x i:ℝ)+H+L at hstep
      rw [hi,pow_succ]
      have hh := mul_le_mul_of_nonneg_right ih.1 (le_trans zero_le_one hL.le)
      have hj := mul_le_mul_of_nonneg_right ih.2 (le_trans zero_le_one hL.le)
      constructor <;> nlinarith only [hstep.1,hstep.2,hAm,hBm,hh,hj]
  exact ⟨(hg k).1.trans (add_le_add_right hA1 _), (add_le_add_right hB1 _).trans (hg k).2⟩

end DiophantineTuple.RegularDescent
#print axioms DiophantineTuple.RegularDescent.branch_envelope
